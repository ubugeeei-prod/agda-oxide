;;; ag2o.el --- Agda editing with the ag2o language server -*- lexical-binding: t; -*-

;; Copyright (C) 2026 agda-oxide contributors
;; SPDX-License-Identifier: MIT
;; Version: 0.1.0
;; Package-Requires: ((emacs "29.1"))
;; Keywords: languages
;; URL: https://github.com/ubugeeei-prod/agda-oxide

;;; Commentary:

;; `ag2o-mode' edits Agda with `ag2o lsp' through the built-in eglot.  It
;; adds an infoview buffer that follows point, goal overlays with their
;; types, Agda mode's interaction commands on its `C-c' keys, Agda's
;; Unicode input method, completion of context names in goals, and eldoc
;; for goals.  Load it with:
;;
;;   (add-to-list 'load-path "~/.emacs.d/ag2o")
;;   (require 'ag2o)
;;
;; See README.md beside this file.

;;; Code:

(require 'eglot)
(require 'ag2o_protocol)
(require 'ag2o_display)
(require 'ag2o_goals)
(require 'ag2o_infoview)
(require 'ag2o_commands)
(require 'ag2o_input)
(require 'ag2o_lens)

(defgroup ag2o nil
  "Agda with the ag2o language server."
  :group 'languages
  :prefix "ag2o-")

(defcustom ag2o-program '("ag2o" "lsp")
  "The command starting the language server, with its arguments."
  :type '(repeat string)
  :group 'ag2o)

(defcustom ag2o-include-directories nil
  "Directories passed to the server with `--include'."
  :type '(repeat directory)
  :group 'ag2o)

(defcustom ag2o-auto-start t
  "Whether `ag2o-mode' starts eglot for the buffer."
  :type 'boolean
  :group 'ag2o)

(defcustom ag2o-input-method t
  "Whether `ag2o-mode' activates the `ag2o' Unicode input method."
  :type 'boolean
  :group 'ag2o)

;;;; Syntax

(defvar ag2o-mode-syntax-table
  (let ((table (make-syntax-table)))
    ;; Agda names contain almost every printable character.
    (dolist (char (string-to-list "!#$%&*+,/:<=>?@\\^|~'_"))
      (modify-syntax-entry char "_" table))
    (modify-syntax-entry ?. "." table)
    (modify-syntax-entry ?\; "." table)
    (modify-syntax-entry ?\" "\"" table)
    ;; `--' to the end of the line and nested `{- -}'.
    (modify-syntax-entry ?\{ "(}1nb" table)
    (modify-syntax-entry ?\} "){4nb" table)
    (modify-syntax-entry ?- "_ 123" table)
    (modify-syntax-entry ?\n ">" table)
    (modify-syntax-entry ?\( "()" table)
    (modify-syntax-entry ?\) ")(" table)
    (modify-syntax-entry ?\[ "(]" table)
    (modify-syntax-entry ?\] ")[" table)
    table)
  "Syntax table of `ag2o-mode'.")

(defconst ag2o-keywords
  '("abstract" "codata" "coinductive" "constructor" "data" "do" "eta-equality"
    "field" "forall" "hiding" "import" "in" "inductive" "infix" "infixl" "infixr"
    "instance" "interleaved" "let" "macro" "module" "mutual" "no-eta-equality"
    "opaque" "open" "overlap" "pattern" "postulate" "primitive" "private" "public"
    "quote" "quoteTerm" "record" "renaming" "rewrite" "syntax" "tactic" "to"
    "unfolding" "unquote" "unquoteDecl" "unquoteDef" "using" "variable" "where" "with")
  "Agda's reserved words.")

(defconst ag2o-font-lock-keywords
  `(("{-#.*?#-}" 0 font-lock-preprocessor-face t)
    (,(concat "\\_<" (regexp-opt ag2o-keywords) "\\_>") . font-lock-keyword-face)
    ("\\_<\\(Set\\|Prop\\|Setω\\|SSet\\)\\(?:[₀-₉0-9]*\\)\\_>" . font-lock-type-face)
    ("[λ∀→=|:]\\|\\_<\\\\\\_>" . font-lock-builtin-face)
    ("^\\s-*\\(\\(?:\\sw\\|\\s_\\)+\\)\\s-+:\\s-" 1 font-lock-function-name-face)
    ("\\_<[0-9]+\\_>" . font-lock-constant-face))
  "Fallback highlighting.  Goals are highlighted by overlays.")

;;;; Keys

(defvar ag2o-mode-map
  (let ((map (make-sparse-keymap)))
    ;; Agda mode's bindings, all under C-c.
    (define-key map (kbd "C-c C-l") #'ag2o-load)
    (define-key map (kbd "C-c C-,") #'ag2o-goal-type-and-context)
    (define-key map (kbd "C-c C-SPC") #'ag2o-give)
    (define-key map (kbd "C-c C-r") #'ag2o-refine)
    (define-key map (kbd "C-c C-c") #'ag2o-case-split)
    (define-key map (kbd "C-c C-d") #'ag2o-infer-type)
    (define-key map (kbd "C-c C-n") #'ag2o-normalize)
    (define-key map (kbd "C-c C-a") #'ag2o-auto)
    (define-key map (kbd "C-c C-s") #'ag2o-solve-one)
    (define-key map (kbd "C-c C-x f") #'ag2o-fills)
    (define-key map (kbd "C-c C-m") #'ag2o-elaborate-and-give)
    (define-key map (kbd "C-c C-f") #'ag2o-next-goal)
    (define-key map (kbd "C-c C-b") #'ag2o-previous-goal)
    (define-key map (kbd "C-c C-?") #'ag2o-goto-goal)
    (define-key map (kbd "C-c C-i") #'ag2o-infoview-toggle)
    (define-key map (kbd "C-c C-u") #'ag2o-insert-symbol)
    (define-key map (kbd "C-c C-x m") #'ag2o-menu)
    (define-key map (kbd "C-c C-x w") #'ag2o-open-browser-infoview)
    map)
  "Keymap of `ag2o-mode'.  Every binding is under the `C-c' prefix.")

;;;; Server

(defclass ag2o-eglot-server (eglot-lsp-server) ()
  :documentation "An eglot connection to `ag2o lsp'.")

(defun ag2o-server-program (&optional _interactive)
  "The server class and command for eglot."
  (cons 'ag2o-eglot-server
        (append ag2o-program
                (mapcan (lambda (directory) (list "--include" (expand-file-name directory)))
                        ag2o-include-directories))))

(add-to-list 'eglot-server-programs '((ag2o-mode :language-id "agda") . ag2o-server-program))

(cl-defmethod eglot-client-capabilities :around ((_server ag2o-eglot-server))
  "Declare the ag2o extension, which enables `ag2o/didCheck', and
`window/showDocument', which opens the browser infoview."
  (let* ((capabilities (cl-call-next-method))
         (window (copy-sequence (plist-get capabilities :window))))
    (setq capabilities (plist-put capabilities :experimental (list :ag2o (list :version 1))))
    (plist-put capabilities :window (plist-put window :showDocument (list :support t)))))

(defcustom ag2o-browser-infoview-in-xwidget t
  "Whether the browser infoview opens in an xwidget when Emacs has them."
  :type 'boolean
  :group 'ag2o)

(defun ag2o-browse (url)
  "Show URL, in an xwidget when available, otherwise with `browse-url'."
  (if (and ag2o-browser-infoview-in-xwidget (featurep 'xwidget-internal)
           (fboundp 'xwidget-webkit-browse-url))
      (xwidget-webkit-browse-url url t)
    (browse-url url)))

(cl-defmethod eglot-handle-request ((_server ag2o-eglot-server) (_method (eql window/showDocument))
                                    &key uri external selection &allow-other-keys)
  "Open URI: a web page in a browser, a file at SELECTION."
  (if (or (ag2o-protocol-true-p external) (string-match-p "\\`https?:" uri))
      (ag2o-browse uri)
    (ag2o-display-visit (list :uri uri :range selection)))
  (list :success t))

(cl-defmethod eglot-handle-notification (_server (_method (eql ag2o/didCheck)) &key uri &allow-other-keys)
  "Refresh goals and the infoview of the buffer the server checked."
  (let* ((path (ag2o-protocol-uri-path uri))
         (buffer (and path (find-buffer-visiting path))))
    (when buffer
      (with-current-buffer buffer
        (ag2o-lens-refresh)
        (ag2o-goals-refresh (lambda (_goals)
                              (when (eq buffer (window-buffer (selected-window)))
                                (ag2o-infoview-schedule))))))))

(defun ag2o-virtual-document (uri)
  "Open the server's read-only document for URI, such as a builtin module."
  (let ((reply (ag2o-protocol-request "agx/virtualDocument" (list :uri uri))))
    (with-current-buffer (get-buffer-create (format "*ag2o %s*" uri))
      (let ((inhibit-read-only t))
        (erase-buffer)
        (insert (or (plist-get reply :text) ""))
        (ag2o-mode)
        (setq buffer-read-only t))
      (pop-to-buffer (current-buffer)))))

(defun ag2o--managed ()
  "Set up the buffer once eglot manages it."
  (when (and (derived-mode-p 'ag2o-mode) (bound-and-true-p eglot--managed-mode))
    (ag2o-input-fetch)
    (ag2o-lens-refresh)
    (ag2o-goals-refresh (lambda (_goals) (ag2o-infoview-schedule)))))

(add-hook 'eglot-managed-mode-hook #'ag2o--managed)

;;;; Mode

;;;###autoload
(defun ag2o-mode-line ()
  "The goal count for the mode line: ` ?3', ` ✓', or nothing."
  (cond (ag2o-goals-lexical "")
        ((null ag2o-goals-version) "")
        ((null ag2o-goals) " ✓")
        (t (format " ?%d" (length ag2o-goals)))))

(define-derived-mode ag2o-mode prog-mode '("Agda" (:eval (ag2o-mode-line)))
  "Major mode for Agda with the ag2o language server.
\\{ag2o-mode-map}"
  :syntax-table ag2o-mode-syntax-table
  (setq-local comment-start "-- ")
  (setq-local comment-start-skip "\\(?:--+\\|{-+\\)[ \t]*")
  (setq-local comment-end "")
  (setq-local indent-tabs-mode nil)
  (setq-local font-lock-defaults '(ag2o-font-lock-keywords))
  (add-hook 'completion-at-point-functions #'ag2o-completion-at-point nil t)
  (add-hook 'eldoc-documentation-functions #'ag2o-eldoc nil t)
  (add-hook 'post-command-hook #'ag2o-infoview-schedule nil t)
  (add-hook 'after-change-functions #'ag2o--after-change nil t)
  (when ag2o-input-method
    (ag2o-input-ensure)
    (when ag2o-input-table
      (set-input-method "ag2o")))
  (ag2o-goals-refresh)
  (when (and ag2o-auto-start buffer-file-name (executable-find (car ag2o-program)))
    (eglot-ensure)))

(defvar-local ag2o--rescan-timer nil)

(defun ag2o--after-change (&rest _)
  "Rescan holes lexically, when idle, if the server provides no goals."
  (when (and ag2o-goals-lexical (not (timerp ag2o--rescan-timer)))
    (let ((buffer (current-buffer)))
      (setq ag2o--rescan-timer
            (run-with-idle-timer
             0.3 nil
             (lambda ()
               (when (buffer-live-p buffer)
                 (with-current-buffer buffer
                   (setq ag2o--rescan-timer nil)
                   (when ag2o-goals-lexical
                     (ag2o-goals--store (ag2o-goals-scan) nil t))))))))))

;;;###autoload
(add-to-list 'auto-mode-alist '("\\.agda\\'" . ag2o-mode))
;;;###autoload
(add-to-list 'auto-mode-alist '("\\.lagda\\.md\\'" . ag2o-mode))

(provide 'ag2o)
;;; ag2o.el ends here
