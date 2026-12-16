;;; ag2o_lens.el --- Code lenses above declarations -*- lexical-binding: t; -*-

;; Copyright (C) 2026 agda-oxide contributors
;; SPDX-License-Identifier: MIT

;;; Commentary:

;; Eglot shows no code lenses.  When the server advertises them, this file
;; requests `textDocument/codeLens' after each check and shows every lens
;; on its own line above its range, such as `✓ checks' or `◯ 2 goals'.  A
;; lens with a command is a button that runs it.

;;; Code:

(require 'ag2o_protocol)
(require 'ag2o_display)

(defcustom ag2o-code-lenses t
  "Whether the server's code lenses are shown above declarations."
  :type 'boolean
  :group 'ag2o)

(defface ag2o-lens-face '((t :inherit shadow :height 0.9))
  "Face of a code lens."
  :group 'ag2o-faces)

(defvar-local ag2o-lens--overlays nil)

(defun ag2o-lens-clear ()
  "Remove the buffer's code lenses."
  (mapc #'delete-overlay ag2o-lens--overlays)
  (setq ag2o-lens--overlays nil))

(defun ag2o-lens--run (command)
  (ag2o-protocol-request "workspace/executeCommand"
                         (list :command (plist-get command :command)
                               :arguments (or (plist-get command :arguments) []))))

(defun ag2o-lens--text (lens)
  (let* ((command (plist-get lens :command))
         (title (or (plist-get command :title) ""))
         (text (copy-sequence title)))
    (if (and command (not (string-empty-p (or (plist-get command :command) ""))))
        (let ((map (make-sparse-keymap))
              (run (lambda () (interactive) (ag2o-lens--run command))))
          (define-key map [mouse-1] run)
          (define-key map (kbd "RET") run)
          (propertize text 'face '(ag2o-lens-face link) 'mouse-face 'highlight
                      'keymap map 'help-echo (format "mouse-1: %s" title)))
      (propertize text 'face 'ag2o-lens-face))))

(defun ag2o-lens-show (lenses)
  "Show LENSES, a sequence of CodeLens plists, above their lines."
  (ag2o-lens-clear)
  (let ((lines (make-hash-table :test #'eql)))
    (seq-doseq (lens lenses)
      (let ((line (plist-get (plist-get (plist-get lens :range) :start) :line)))
        (puthash line (append (gethash line lines) (list lens)) lines)))
    (maphash
     (lambda (line group)
       (save-excursion
         (goto-char (ag2o-protocol-point (list :line line :character 0)))
         (let* ((indent (make-string (current-indentation) ?\s))
                (overlay (make-overlay (line-beginning-position) (line-beginning-position))))
           (overlay-put overlay 'ag2o-lens t)
           (overlay-put overlay 'before-string
                        (concat indent (mapconcat #'ag2o-lens--text group "  ") "\n"))
           (push overlay ag2o-lens--overlays))))
     lines)))

(defun ag2o-lens-refresh ()
  "Request the buffer's code lenses and show them."
  (when (and ag2o-code-lenses (ag2o-protocol-server)
             (ag2o-protocol-has-capability :codeLensProvider))
    (let ((buffer (current-buffer)))
      (ag2o-protocol-request
       "textDocument/codeLens" (list :textDocument (ag2o-protocol-document))
       (lambda (lenses)
         (when (buffer-live-p buffer)
           (with-current-buffer buffer (ag2o-lens-show lenses))))))))

(provide 'ag2o_lens)
;;; ag2o_lens.el ends here
