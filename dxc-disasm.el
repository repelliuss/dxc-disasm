;;; dxc-disasm.el --- Source-synced DXC disassembly -*- lexical-binding: t; -*-

;; Author: Sami Batuhan Basmaz Olmez <repelliuss@gmail.com>
;; Version: 0.1.0
;; Package-Requires: ((emacs "29.1"))
;; Keywords: languages tools hlsl shader
;; SPDX-License-Identifier: GPL-3.0-or-later

;;; Commentary:

;; Compiles an HLSL buffer with dxc and -Zi, then shows the disassembly
;; with each instruction mapped back to a line of the buffer (inlined code
;; maps to its call site).  Moving point or the region highlights the
;; matching instructions; RET on an instruction visits its source line.
;;
;; The buffer's current text is compiled, unsaved edits included.  Relative
;; includes resolve against the shader's real directory.
;;
;;   `dxc-disasm'                   show the disassembly (C-u: -Od)
;;   `dxc-disasm-edit-arguments'    edit the dxc arguments for this buffer
;;   `dxc-disasm-follow-mode'       follow the selected shader buffer
;;   `dxc-disasm-auto-refresh-mode' recompile after saving (or idling)
;;
;; Compiler arguments come from `dxc-disasm-arguments-function' (called in
;; the shader buffer with a callback) or, without one, from
;; `dxc-disasm-arguments'.  `lsp-hlsl' provides a function that asks
;; HLSL-LSP for the effective configuration.

;;; Code:

(require 'cl-lib)
(require 'subr-x)
(require 'seq)
(require 'imenu)

(declare-function treesit-parser-list "treesit")
(declare-function treesit-node-at "treesit")
(declare-function treesit-node-type "treesit")
(declare-function treesit-parent-until "treesit")
(declare-function treesit-defun-name "treesit")

(defgroup dxc-disasm nil
  "Source-synced DXC disassembly."
  :group 'tools)

(defcustom dxc-disasm-executable nil
  "Path to dxc.  Nil searches `exec-path'."
  :type '(choice (const :tag "Search" nil) file)
  :group 'dxc-disasm)

(defcustom dxc-disasm-arguments nil
  "List of dxc arguments, for example (\"-T\" \"cs_6_6\" \"-E\" \"main\").
Used when `dxc-disasm-arguments-function' is nil.  Set per project with
directory-local variables."
  :type '(repeat string)
  :safe #'listp
  :group 'dxc-disasm)

(defvar-local dxc-disasm-arguments-function nil
  "Function supplying dxc arguments, called in the shader buffer.
It receives CALLBACK and must call it, possibly later, with the list of
arguments and optionally a fallback dxc path.")

(defcustom dxc-disasm-message-function #'dxc-disasm-default-message
  "Function that shows a message to the user.
It is called with a LEVEL, one of `info' or `error', and the TEXT."
  :type 'function
  :group 'dxc-disasm)

(defun dxc-disasm-default-message (_level text)
  "Show TEXT in the echo area."
  (message "%s" text))

(defun dxc-disasm--notify (level format &rest args)
  "Pass a message built from FORMAT and ARGS, at LEVEL, to the message function."
  (funcall dxc-disasm-message-function level (apply #'format format args)))

(defcustom dxc-disasm-modes '(hlsl-mode hlsl-ts-mode)
  "Major modes whose buffers `dxc-disasm-follow-mode' follows."
  :type '(repeat symbol)
  :group 'dxc-disasm)

(defcustom dxc-disasm-lib-exports t
  "Which functions to export when compiling a lib_* shader.
dxc drops the code of functions that are not exported.  When the arguments
have -T lib_* but no -exports:
- t exports every function `imenu' finds in the buffer.  Functions dxc
  cannot export (resource parameters) are dropped, and if dxc still fails
  only the function at point is exported.
- `at-point' exports only the function at point.
- nil compiles the arguments as they are."
  :type '(choice (const :tag "All functions, then the one at point" t)
                 (const :tag "Function at point" at-point)
                 (const :tag "None" nil))
  :group 'dxc-disasm)

(defcustom dxc-disasm-auto-refresh-idle-delay nil
  "Idle seconds after an edit before `dxc-disasm-auto-refresh-mode' recompiles.
Nil recompiles only after saving."
  :type '(choice (const :tag "Only on save" nil) number)
  :group 'dxc-disasm)

(defface dxc-disasm-highlight-face '((t :inherit highlight))
  "Face for disassembly lines that belong to the selected source lines."
  :group 'dxc-disasm)

(defface dxc-disasm-source-face '((t :inherit secondary-selection))
  "Face for the source line that belongs to the disassembly line at point."
  :group 'dxc-disasm)

(defconst dxc-disasm-buffer-name "*DXC Disassembly*")

(defvar-local dxc-disasm--source nil
  "Shader buffer whose disassembly the current buffer shows.")

(defvar-local dxc-disasm--map nil
  "Vector from disassembly buffer line to source line, or nil.")

(defvar-local dxc-disasm--reverse nil
  "Hash table from source line to disassembly buffer lines.")

(defvar-local dxc-disasm--overlays nil
  "Highlight overlays in the disassembly buffer.")

(defvar-local dxc-disasm--margin-overlays nil
  "Overlays showing source line numbers in the left margin.")

(defvar-local dxc-disasm--od nil
  "Non-nil when the disassembly in this buffer was compiled with -Od.")

(defvar-local dxc-disasm--args nil
  "Edited dxc arguments for this shader, or nil to use the usual ones.")

(defvar dxc-disasm--args-history nil)

(defvar-local dxc-disasm--exports nil
  "Functions passed to -exports by `dxc-disasm-lib-exports' last time.")

(defvar-local dxc-disasm--skipped nil
  "Functions left out of -exports because dxc cannot export them.")

(defvar-local dxc-disasm--note nil
  "Why only one function was exported last time, or nil.")

(defvar-local dxc-disasm--target nil
  "Disassembly buffer shown for this source buffer.")

(defvar-local dxc-disasm--last nil
  "Last source line range synced to the disassembly buffer.")

(defvar-local dxc-disasm--overlay nil
  "Overlay marking the source line for the disassembly line at point.")

;;; Debug-info index

(defun dxc-disasm--attr (attrs key)
  "Return the number after KEY in metadata ATTRS, ignoring a leading `!'."
  (let ((case-fold-search nil))
    (when (string-match (format "\\_<%s: !?\\([0-9]+\\)" key) attrs)
      (string-to-number (match-string 1 attrs)))))

(defun dxc-disasm--metadata ()
  "Return a table from metadata id to (KIND . ATTRIBUTES) in this buffer."
  (let ((table (make-hash-table :test 'eql)))
    (save-excursion
      (goto-char (point-min))
      (while (re-search-forward
              "^!\\([0-9]+\\) = \\(?:distinct \\)?!\\(DI[A-Za-z]+\\)(\\(.*\\))$" nil t)
        (puthash (string-to-number (match-string 1))
                 (cons (match-string 2) (match-string 3)) table)))
    table))

(defun dxc-disasm--normalize (path)
  "Return PATH in a comparable form."
  (downcase (subst-char-in-string ?\\ ?/ (replace-regexp-in-string "\\\\\\\\" "/" path))))

(defun dxc-disasm--file-p (table scope source cache)
  "Return non-nil when the DIFile reached from SCOPE is SOURCE.
CACHE memoizes by scope id."
  (let ((hit (gethash scope cache 'none)))
    (if (not (eq hit 'none))
        hit
      (let ((id scope) file (guard 0))
        (while (and id (not file) (< guard 64))
          (let ((attrs (cdr (gethash id table))))
            (setq file (and attrs (dxc-disasm--attr attrs "file"))
                  id (and attrs (not file) (dxc-disasm--attr attrs "scope"))
                  guard (1+ guard))))
        (let* ((attrs (and file (cdr (gethash file table))))
               (name (and attrs (string-match "filename: \"\\([^\"]*\\)\"" attrs)
                          (match-string 1 attrs))))
          (puthash scope (and name (equal (dxc-disasm--normalize name) source))
                   cache))))))

(defun dxc-disasm--line (table dbg source cache)
  "Resolve debug location DBG to a line of SOURCE, following inlining."
  (let ((id dbg) line (guard 0))
    (while (and id (not line) (< guard 32))
      (let* ((attrs (cdr (gethash id table)))
             (scope (and attrs (dxc-disasm--attr attrs "scope"))))
        (if (and scope (dxc-disasm--file-p table scope source cache))
            (setq line (dxc-disasm--attr attrs "line"))
          (setq id (and attrs (dxc-disasm--attr attrs "inlinedAt"))))
        (setq guard (1+ guard))))
    line))

(defun dxc-disasm--index (source-file)
  "Build the line maps for the disassembly in this buffer.
SOURCE-FILE is the shader that was compiled.  Return the number of mapped lines."
  (let* ((table (dxc-disasm--metadata))
         (cache (make-hash-table :test 'eql))
         (source (dxc-disasm--normalize (expand-file-name source-file)))
         (map (make-vector (+ 2 (count-lines (point-min) (point-max))) nil))
         (reverse (make-hash-table :test 'eql))
         (mapped 0)
         (n 1))
    (save-excursion
      (goto-char (point-min))
      (while (not (eobp))
        (let* ((bol (line-beginning-position))
               (eol (line-end-position))
               (dbg (and (re-search-forward ", !dbg !\\([0-9]+\\)" eol t)
                         (string-to-number (match-string 1))))
               (line (and dbg (dxc-disasm--line table dbg source cache))))
          (when line
            (aset map n line)
            (push n (gethash line reverse))
            (cl-incf mapped)
            (let ((ov (make-overlay bol bol)))
              (overlay-put ov 'before-string
                           (propertize " " 'display
                                       `((margin left-margin)
                                         ,(propertize (format "%5d" line) 'face 'shadow))))
              (push ov dxc-disasm--margin-overlays)))
          (forward-line 1)
          (cl-incf n))))
    (maphash (lambda (k v) (puthash k (nreverse v) reverse)) reverse)
    (setq dxc-disasm--map map
          dxc-disasm--reverse reverse)
    mapped))

;;; Source <-> disassembly sync

(defun dxc-disasm--clear ()
  "Remove highlight overlays from the disassembly buffer."
  (mapc #'delete-overlay dxc-disasm--overlays)
  (setq dxc-disasm--overlays nil))

(defun dxc-disasm--highlight (first last window)
  "Highlight disassembly lines for source lines FIRST to LAST in WINDOW."
  (dxc-disasm--clear)
  (let (lines)
    (cl-loop for l from first to (min last (+ first 2000))
             do (setq lines (nconc lines (copy-sequence
                                          (gethash l dxc-disasm--reverse)))))
    (when lines
      (dolist (n lines)
        (save-excursion
          (goto-char (point-min))
          (forward-line (1- n))
          (let ((ov (make-overlay (line-beginning-position) (min (point-max) (1+ (line-end-position))))))
            (overlay-put ov 'face 'dxc-disasm-highlight-face)
            (push ov dxc-disasm--overlays))))
      (let* ((sorted (sort (copy-sequence lines) #'<))
             (low (car sorted))
             (height (window-body-height window))
             (high (car (last sorted)))
             (run-end low)
             middle)
        ;; Center everything when it fits; else the first cluster (gaps <= 3).
        (when (>= (- high low) height)
          (while (and (cdr (memq run-end sorted))
                      (<= (- (cadr (memq run-end sorted)) run-end) 3))
            (setq run-end (cadr (memq run-end sorted))))
          (setq high (min run-end (+ low (1- height)))))
        (setq middle (/ (+ low high) 2))
        (save-excursion
          (goto-char (point-min))
          (forward-line (1- low))
          (set-window-point window (point))
          (forward-line (- middle low (/ height 2)))
          (set-window-start window (point)))))))

(defun dxc-disasm--sync-from-source ()
  "Follow the source cursor or region in the disassembly buffer."
  (let ((buf dxc-disasm--target))
    (if (or (not (buffer-live-p buf))
            (not (eq (buffer-local-value 'dxc-disasm--source buf)
                     (current-buffer))))
        (remove-hook 'post-command-hook #'dxc-disasm--sync-from-source t)
      (let ((window (get-buffer-window buf)))
        (when window
          (let* ((beg (if (use-region-p) (region-beginning) (point)))
                 (end (if (use-region-p)
                          (if (and (> (region-end) beg)
                                   (save-excursion (goto-char (region-end)) (bolp)))
                              (1- (region-end))
                            (region-end))
                        (point)))
                 (range (cons (line-number-at-pos beg) (line-number-at-pos end))))
            (unless (equal range dxc-disasm--last)
              (setq dxc-disasm--last range)
              (with-current-buffer buf
                (dxc-disasm--highlight (car range) (cdr range) window)))))))))

(defun dxc-disasm--source-line-at-point ()
  "Return the source line for the disassembly line at point, or nil.
Instructions without a location use the closest earlier mapped line."
  (let ((n (line-number-at-pos)) line)
    (while (and (> n 0) (not line))
      (setq line (aref dxc-disasm--map n)
            n (1- n)))
    line))

(defun dxc-disasm--clear-source-mark (&optional source)
  "Remove the disassembly line's mark from SOURCE, or the current buffer."
  (with-current-buffer (or source (current-buffer))
    (when dxc-disasm--overlay
      (delete-overlay dxc-disasm--overlay)
      (setq dxc-disasm--overlay nil))))

(defun dxc-disasm--unmark-when-away (&rest _)
  "Remove source marks unless the selected window shows their disassembly."
  (dolist (buf (buffer-list))
    (with-current-buffer buf
      (when (and dxc-disasm--overlay
                 (not (eq (window-buffer (selected-window)) dxc-disasm--target)))
        (dxc-disasm--clear-source-mark)))))

(add-hook 'window-selection-change-functions #'dxc-disasm--unmark-when-away)
(add-hook 'window-buffer-change-functions #'dxc-disasm--unmark-when-away)

(defun dxc-disasm--sync-from-disasm ()
  "Mark the source line that belongs to the disassembly line at point."
  (let ((source dxc-disasm--source))
    (when (and (buffer-live-p source) dxc-disasm--map)
      (let ((line (dxc-disasm--source-line-at-point)))
        (with-current-buffer source
          (when dxc-disasm--overlay (delete-overlay dxc-disasm--overlay))
          (when line
            (save-excursion
              (goto-char (point-min))
              (forward-line (1- line))
              (setq dxc-disasm--overlay
                    (make-overlay (line-beginning-position)
                                  (min (point-max) (1+ (line-end-position)))))
              (overlay-put dxc-disasm--overlay 'face 'dxc-disasm-source-face)
              (let ((window (get-buffer-window source)))
                (when window
                  (set-window-point window (line-beginning-position)))))))))))

(defun dxc-disasm-goto-source ()
  "Visit the source line for the disassembly line at point."
  (interactive)
  (let ((line (dxc-disasm--source-line-at-point))
        (source dxc-disasm--source))
    (unless (and line (buffer-live-p source))
      (user-error "No source line for this instruction"))
    (pop-to-buffer source)
    (goto-char (point-min))
    (forward-line (1- line))
    (back-to-indentation)))

;;; Disassembly buffer

(define-derived-mode dxc-disasm-mode special-mode "DXC-Disasm"
  "Disassembly with source lines in the left margin.
\\<dxc-disasm-mode-map>\\[dxc-disasm-goto-source] visits the source line."
  (setq-local truncate-lines t
              left-margin-width 6
              bidi-display-reordering nil
              revert-buffer-function (lambda (&rest _) (dxc-disasm-refresh)))
  (add-hook 'post-command-hook #'dxc-disasm--sync-from-disasm nil t)
  (add-hook 'kill-buffer-hook
            (lambda ()
              (when (buffer-live-p dxc-disasm--source)
                (dxc-disasm--clear-source-mark dxc-disasm--source)))
            nil t))

(define-key dxc-disasm-mode-map (kbd "RET") #'dxc-disasm-goto-source)
(define-key dxc-disasm-mode-map (kbd "g") #'dxc-disasm-refresh)
(define-key dxc-disasm-mode-map (kbd "a") #'dxc-disasm-edit-arguments)

(defun dxc-disasm-refresh (&optional toggle-od)
  "Recompile the shader and refresh this disassembly.
With TOGGLE-OD (prefix argument), switch between optimized and -Od."
  (interactive "P")
  (let ((source dxc-disasm--source)
        (od (if toggle-od (not dxc-disasm--od) dxc-disasm--od)))
    (unless (buffer-live-p source) (user-error "The source buffer is gone"))
    (with-current-buffer source (dxc-disasm od))))

(defun dxc-disasm--show (source output optimized file)
  "Show disassembly file OUTPUT for SOURCE, compiled from FILE.
OPTIMIZED is nil when -Od was used."
  (let ((buf (get-buffer-create dxc-disasm-buffer-name))
        (custom (buffer-local-value 'dxc-disasm--args source))
        (exports (buffer-local-value 'dxc-disasm--exports source))
        (skipped (buffer-local-value 'dxc-disasm--skipped source))
        (note (buffer-local-value 'dxc-disasm--note source))
        mapped)
    (with-current-buffer buf
      (let ((inhibit-read-only t)
            (coding-system-for-read 'utf-8-unix))
        (remove-overlays (point-min) (point-max))
        (dxc-disasm-mode)
        (setq dxc-disasm--source source)
        (erase-buffer)
        (insert-file-contents output)
        (setq mapped (dxc-disasm--index file)
              dxc-disasm--od (not optimized)
              mode-name (format "DXC-Disasm[%s%s%s]"
                                (if optimized "optimized" "unoptimized -Od")
                                (if custom ", custom args" "")
                                 (if exports (format ", %d exports" (length exports)) "")))
        (goto-char (point-min))))
    (with-current-buffer source
      (setq dxc-disasm--target buf
            dxc-disasm--last nil)
      (add-hook 'post-command-hook #'dxc-disasm--sync-from-source nil t))
    (let ((window (display-buffer
                   buf '((display-buffer-reuse-window display-buffer-pop-up-window)))))
      (when window (set-window-margins window 6)))
    (dxc-disasm--notify 'info "dxc-disasm: %d instructions mapped to source (%s)%s%s%s"
                        mapped (if optimized "optimized" "unoptimized, -Od")
                        (if (zerop mapped)
                            " - no code generated; a lib_* profile drops functions that are not exported or an entry point"
                          "")
                        (if skipped
                            (concat "; not exported - " (dxc-disasm--skipped-summary skipped))
                          "")
                        (if note (concat "; " note) ""))))

;;; Compilation

(defun dxc-disasm--arguments (source callback)
  "Call CALLBACK with the dxc arguments of SOURCE and a fallback dxc path."
  (with-current-buffer source
    (cond (dxc-disasm--args (funcall callback dxc-disasm--args nil))
          (dxc-disasm-arguments-function
           (funcall dxc-disasm-arguments-function callback))
          (t (funcall callback dxc-disasm-arguments nil)))))

(defun dxc-disasm--executable (fallback)
  "Return the dxc executable, using FALLBACK as a last resort."
  (or (and dxc-disasm-executable (file-executable-p dxc-disasm-executable)
           dxc-disasm-executable)
      (executable-find "dxc")
      (and fallback (file-executable-p fallback) fallback)
      (user-error "No dxc.exe found; set `dxc-disasm-executable', put dxc on `exec-path', or (with lsp-hlsl) set `lsp-hlsl-dxc-runtime-directory' to a folder holding dxc.exe.  HLSL-LSP bundles only dxcompiler.dll")))

(defun dxc-disasm--imenu-functions (source)
  "Return an alist (NAME . POSITION) of the functions `imenu' finds in SOURCE.
The index comes from the major mode, bypassing any LSP client."
  (with-current-buffer source
    (let ((index (and imenu-create-index-function
                      (ignore-errors
                        (save-excursion
                          (funcall (advice--cd*r imenu-create-index-function))))))
          functions)
      (dolist (category index)
        (when (and (imenu--subalist-p category)
                   (string-match-p "function\\|method" (car category)))
          (dolist (entry (cdr category))
            (when (and (stringp (car entry))
                       (string-match-p "\\`[[:alpha:]_][[:alnum:]_]*\\'" (car entry))
                       (not (assoc (car entry) functions)))
              (push (cons (car entry)
                          (if (markerp (cdr entry)) (marker-position (cdr entry)) (cdr entry)))
                    functions)))))
      (nreverse functions))))

(defun dxc-disasm--function-at-point (source)
  "Return the name of the function containing point in SOURCE, or nil.
Uses tree-sitter when SOURCE has a parser, otherwise the `imenu' index."
  (with-current-buffer source
    (or (and (fboundp 'treesit-parser-list) (treesit-parser-list)
             (let* ((node (treesit-node-at (point)))
                    (function (treesit-parent-until
                               node (lambda (n) (equal (treesit-node-type n) "function_definition")) t))
                    (name (and function (treesit-defun-name function))))
               (and name (string-match-p "\\`[[:alpha:]_][[:alnum:]_]*\\'" name) name)))
        (let ((point (point)) name (best -1))
          (dolist (function (dxc-disasm--imenu-functions source))
            (when (and (integerp (cdr function)) (<= (cdr function) point) (> (cdr function) best))
              (setq name (car function)
                    best (cdr function))))
          name))))

(defun dxc-disasm--auto-exports (source args)
  "Return the functions to export for SOURCE compiled with ARGS, or nil."
  (let ((profile (cadr (member "-T" args))))
    (and profile (string-prefix-p "lib_" profile)
         (not (member "-exports" args))
         (not (member "-default-linkage" args))
         (if (eq dxc-disasm-lib-exports 'at-point)
             (let ((name (dxc-disasm--function-at-point source)))
               (and name (list name)))
           (mapcar #'car (dxc-disasm--imenu-functions source))))))

(defun dxc-disasm--unexportable (log exports)
  "Return an alist (NAME . REASON) of the EXPORTS that LOG says dxc rejected.
REASON is `resource' for a resource parameter, or `missing' when the
function is not in the compiled code, for example inside an #if."
  (let (found)
    (dolist (rule '(("Exported function [^?\n]*\\?\\([^@\n]+\\)@@.*must not contain a resource" . resource)
                    ("Could not find target for export: \\([^ \n]+\\)" . missing)))
      (let ((start 0))
        (while (string-match (car rule) log start)
          (push (cons (match-string 1 log) (cdr rule)) found)
          (setq start (match-end 0)))))
    (seq-filter (lambda (entry) (member (car entry) exports)) (nreverse found))))

(defun dxc-disasm--skipped-summary (skipped)
  "Describe the SKIPPED (NAME . REASON) functions for the user."
  (let (parts)
    (dolist (reason '(missing resource))
      (let ((names (mapcar #'car (seq-filter (lambda (s) (eq (cdr s) reason)) skipped))))
        (when names
          (push (format "%s: %s"
                        (if (eq reason 'missing)
                            "not in the compiled code (inside an #if? select a variant)"
                          "resource parameter")
                        (string-join names ", "))
                parts))))
    (string-join (nreverse parts) "; ")))

(defun dxc-disasm--first-error (log)
  "Return the first error line of LOG."
  (if (string-match "error: .*" log) (match-string 0 log) "unknown error"))

(defconst dxc-disasm--export-caveat
  "A lib_* shader cannot export functions that use static global resources (such as descriptor heap globals).  Export other functions with -exports (press a in the disassembly buffer), or set `dxc-disasm-lib-exports' to nil."
  "Hint shown when compiling with exported functions failed.")

(defconst dxc-disasm--missing-caveat
  "The function is not in the compiled code, probably because it is inside an #if that the arguments do not enable.  Select a variant or add a -D define with a (the edit-arguments key)."
  "Hint shown when an exported function does not exist in the compiled code.")

(defun dxc-disasm--run (source args fallback unoptimized &optional exports skipped note)
  "Compile SOURCE with ARGS and show the disassembly.
FALLBACK is a dxc path used when none is configured or on `exec-path'.
EXPORTS is the list of functions to export, or `none' for no exports; nil
chooses them as `dxc-disasm-lib-exports' says.  SKIPPED is the alist
(NAME . REASON) of functions already dropped because dxc cannot export them.
NOTE explains why only the function at point is exported."
  (unless args (user-error "No dxc arguments; set `dxc-disasm-arguments'"))
  (let* ((base-args args)
         (exports (cond ((eq exports 'none) nil)
                        (exports exports)
                        (dxc-disasm-lib-exports
                         (dxc-disasm--auto-exports source args))))
         (args (if exports
                   (append args (list "-exports" (string-join exports ";")))
                 args))
         (dxc (with-current-buffer source (dxc-disasm--executable fallback)))
         (dir (file-name-directory (buffer-file-name source)))
         (tmpdir (make-temp-file "dxc-src" t))
         (file (expand-file-name (file-name-nondirectory (buffer-file-name source))
                                 tmpdir))
         (output (make-temp-file "dxc-disasm" nil ".txt"))
         (object (make-temp-file "dxc-object" nil ".dxil"))
         (log (generate-new-buffer " *dxc-disasm*" t))
         (command (append (list dxc "-I" dir) args
                          (and unoptimized '("-Od"))
                          (list "-Zi" "-Qembed_debug" "-Fc" output "-Fo" object file))))
    (with-current-buffer source
      (let ((coding-system-for-write 'utf-8-unix))
        (save-restriction
          (widen)
          (write-region (point-min) (point-max) file nil 'silent))))
    (make-process
     :name "dxc-disasm" :buffer log :command command :noquery t
     :sentinel
     (lambda (process _event)
       (when (memq (process-status process) '(exit signal))
         (unwind-protect
             (let* ((ok (eq (process-exit-status process) 0))
                    (text (with-current-buffer log (string-trim (buffer-string))))
                    (bad (and exports (not ok) (dxc-disasm--unexportable text exports)))
                    (rest (seq-remove (lambda (e) (assoc e bad)) exports))
                    (name (and exports (not ok) (not bad) (not note)
                               (eq dxc-disasm-lib-exports t)
                               (buffer-live-p source)
                               (dxc-disasm--function-at-point source))))
               (cond ((not (buffer-live-p source)))
                     (ok
                      (with-current-buffer source
                        (setq dxc-disasm--exports exports
                              dxc-disasm--skipped skipped
                              dxc-disasm--note note))
                      (dxc-disasm--show source output (not unoptimized) file))
                     (bad
                      (dxc-disasm--run source base-args fallback unoptimized
                                       (or rest 'none) (append skipped bad) note))
                     ((and name (not (equal exports (list name))))
                      (dxc-disasm--run
                       source base-args fallback unoptimized (list name) nil
                       (format "exporting every function failed (%s), so only %s is exported"
                               (dxc-disasm--first-error text) name)))
                     (t (dxc-disasm--notify 'error "dxc-disasm: dxc failed%s: %s%s"
                                            (if exports " with exported functions" "")
                                            text
                                            (cond ((not exports) "")
                                                  ((string-match-p "Could not find target for export" text)
                                                   (concat "\n" dxc-disasm--missing-caveat))
                                                  (t (concat "\n" dxc-disasm--export-caveat)))))))
           (ignore-errors (delete-file output))
           (ignore-errors (delete-file object))
           (ignore-errors (delete-directory tmpdir t))
           (kill-buffer log)))))))

;;;###autoload
(defun dxc-disasm (&optional unoptimized)
  "Show disassembly synced with this shader's source.
With UNOPTIMIZED (prefix argument), compile with -Od so every source line
keeps its own instructions.  Moving point or the region highlights the
matching instructions; RET on an instruction visits its source line."
  (interactive "P")
  (unless buffer-file-name (user-error "Buffer is not visiting a file"))
  (let ((source (current-buffer)))
    (dxc-disasm--arguments
     source
     (lambda (args &optional fallback)
       (when (buffer-live-p source)
         (dxc-disasm--run source args fallback unoptimized))))))

;;;###autoload
(defun dxc-disasm-edit-arguments (&optional reset)
  "Edit the dxc arguments used for this shader's disassembly.
The prompt starts from the usual arguments.  With RESET (prefix argument),
go back to them.  -Od, -Zi and the output options are added on top."
  (interactive "P")
  (let* ((in-disasm (derived-mode-p 'dxc-disasm-mode))
         (source (if in-disasm dxc-disasm--source (current-buffer)))
         (od (and in-disasm dxc-disasm--od)))
    (unless (buffer-live-p source) (user-error "The source buffer is gone"))
    (if reset
        (with-current-buffer source
          (setq dxc-disasm--args nil)
          (dxc-disasm od))
      (dxc-disasm--arguments
       source
       (lambda (args &optional _fallback)
         ;; Reading in a process callback is unreliable; defer to the main loop.
         (run-at-time
          0 nil
          (lambda ()
            (when (buffer-live-p source)
              (with-current-buffer source
                (setq dxc-disasm--args
                      (split-string-and-unquote
                       (read-string "dxc arguments: "
                                    (combine-and-quote-strings args)
                                    'dxc-disasm--args-history)))
                (dxc-disasm od))))))))))

;;; Follow mode

(defun dxc-disasm--shader-buffer-p (buffer)
  "Non-nil when BUFFER is a file buffer that `dxc-disasm' can compile."
  (with-current-buffer buffer
    (and buffer-file-name
         (or dxc-disasm-arguments-function
             (apply #'derived-mode-p dxc-disasm-modes)))))

(defvar dxc-disasm-follow--timer nil)

(defun dxc-disasm-follow--update ()
  "Show the disassembly of the selected buffer if it is a shader."
  (setq dxc-disasm-follow--timer nil)
  (let ((disasm (get-buffer dxc-disasm-buffer-name))
        (buffer (window-buffer (selected-window))))
    (when (and disasm
               (get-buffer-window disasm 'visible)
               (not (eq buffer disasm))
               (not (eq buffer (buffer-local-value 'dxc-disasm--source disasm)))
               (dxc-disasm--shader-buffer-p buffer))
      (let ((od (buffer-local-value 'dxc-disasm--od disasm)))
        (with-current-buffer buffer
          (condition-case err
              (dxc-disasm od)
            (error (dxc-disasm--notify 'error "dxc-disasm follow: %s" (error-message-string err)))))))))

(defun dxc-disasm-follow-schedule (&rest _)
  "Update the disassembly shortly after the selected buffer changes."
  (when (timerp dxc-disasm-follow--timer) (cancel-timer dxc-disasm-follow--timer))
  (setq dxc-disasm-follow--timer
        (run-with-idle-timer 0.3 nil #'dxc-disasm-follow--update)))

;;;###autoload
(define-minor-mode dxc-disasm-follow-mode
  "Keep the disassembly on the selected shader buffer.
Once a disassembly window is open (`dxc-disasm'), moving to another
shader buffer, for example through go to definition, recompiles and shows
that buffer's disassembly in the same window."
  :global t
  :group 'dxc-disasm
  (if dxc-disasm-follow-mode
      (progn
        (add-hook 'window-selection-change-functions #'dxc-disasm-follow-schedule)
        (add-hook 'window-buffer-change-functions #'dxc-disasm-follow-schedule))
    (remove-hook 'window-selection-change-functions #'dxc-disasm-follow-schedule)
    (remove-hook 'window-buffer-change-functions #'dxc-disasm-follow-schedule)))

;;; Auto refresh

(defvar dxc-disasm-auto-refresh--timer nil)

(defun dxc-disasm-auto-refresh--due-p (buffer)
  "Non-nil when BUFFER has a visible disassembly."
  (let ((target (buffer-local-value 'dxc-disasm--target buffer)))
    (and (buffer-live-p target)
         (get-buffer-window target 'visible)
         (eq (buffer-local-value 'dxc-disasm--source target) buffer))))

(defun dxc-disasm-auto-refresh--run (buffer)
  "Recompile BUFFER if its disassembly is visible."
  (setq dxc-disasm-auto-refresh--timer nil)
  (when (and (buffer-live-p buffer) (dxc-disasm-auto-refresh--due-p buffer))
    (with-current-buffer buffer
      (condition-case err
          (dxc-disasm (buffer-local-value 'dxc-disasm--od dxc-disasm--target))
        (error (dxc-disasm--notify 'error "dxc-disasm refresh: %s" (error-message-string err)))))))

(defun dxc-disasm-auto-refresh--after-save ()
  "Recompile after saving."
  (dxc-disasm-auto-refresh--run (current-buffer)))

(defun dxc-disasm-auto-refresh--after-change (&rest _)
  "Recompile after idling when `dxc-disasm-auto-refresh-idle-delay' is set."
  (when (and dxc-disasm-auto-refresh-idle-delay
             (dxc-disasm-auto-refresh--due-p (current-buffer)))
    (when (timerp dxc-disasm-auto-refresh--timer)
      (cancel-timer dxc-disasm-auto-refresh--timer))
    (setq dxc-disasm-auto-refresh--timer
          (run-with-idle-timer dxc-disasm-auto-refresh-idle-delay nil
                               #'dxc-disasm-auto-refresh--run (current-buffer)))))

;;;###autoload
(define-minor-mode dxc-disasm-auto-refresh-mode
  "Recompile the visible disassembly after the shader is saved.
With `dxc-disasm-auto-refresh-idle-delay' it also recompiles after edits."
  :global t
  :group 'dxc-disasm
  (if dxc-disasm-auto-refresh-mode
      (progn
        (add-hook 'after-save-hook #'dxc-disasm-auto-refresh--after-save)
        (add-hook 'after-change-functions #'dxc-disasm-auto-refresh--after-change))
    (remove-hook 'after-save-hook #'dxc-disasm-auto-refresh--after-save)
    (remove-hook 'after-change-functions #'dxc-disasm-auto-refresh--after-change)))

(provide 'dxc-disasm)
;;; dxc-disasm.el ends here
