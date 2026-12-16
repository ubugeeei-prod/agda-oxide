;;; ag2o_display.el --- Insert the protocol's Display values -*- lexical-binding: t; -*-

;; Copyright (C) 2026 agda-oxide contributors
;; SPDX-License-Identifier: MIT

;;; Commentary:

;; A `Display' is printed text with UTF-16 spans naming the kind of each
;; part and, optionally, its definition.  This file inserts one with a
;; face per kind and a button on each name that has a definition.

;;; Code:

(require 'button)
(require 'ag2o_protocol)

(defgroup ag2o-faces nil
  "Faces of the ag2o infoview and goals."
  :group 'ag2o
  :prefix "ag2o-")

(defface ag2o-goal-face '((t :inherit warning :underline t))
  "Face of a goal in the source buffer.")
(defface ag2o-goal-type-face '((t :inherit shadow :slant italic))
  "Face of the goal type shown after a goal.")
(defface ag2o-header-face '((t :inherit bold))
  "Face of an infoview section header.")
(defface ag2o-turnstile-face '((t :inherit font-lock-builtin-face :weight bold))
  "Face of the turnstile before a goal type.")
(defface ag2o-hidden-face '((t :inherit shadow))
  "Face of hidden context entries and notes.")
(defface ag2o-diff-added-face '((((background dark)) :background "#1f3a24")
                                (t :background "#dff3df"))
  "Face of a context entry added since the goal's previous state.")
(defface ag2o-diff-changed-face '((((background dark)) :background "#3a351f")
                                  (t :background "#f6efd4"))
  "Face of an entry or goal type that changed.")
(defface ag2o-diff-removed-face '((((background dark)) :background "#3f2020" :strike-through t)
                                  (t :background "#f8dede" :strike-through t))
  "Face of an entry removed since the goal's previous state.")

(defconst ag2o-display-faces
  '(("name" . font-lock-variable-name-face)
    ("constructor" . font-lock-constant-face)
    ("function" . font-lock-function-name-face)
    ("postulate" . font-lock-builtin-face)
    ("datatype" . font-lock-type-face)
    ("record" . font-lock-type-face)
    ("field" . font-lock-property-use-face)
    ("bound" . font-lock-variable-name-face)
    ("meta" . warning)
    ("keyword" . font-lock-keyword-face)
    ("literal" . font-lock-number-face))
  "The face of each span kind.")

(defun ag2o-display-text (display)
  "The text of DISPLAY, a Display plist or a string."
  (cond ((stringp display) display)
        ((and (listp display) (stringp (plist-get display :text))) (plist-get display :text))
        (t "")))

(defun ag2o-display-one-line (display &optional limit)
  "DISPLAY on one line, cut to LIMIT characters with an ellipsis."
  (let ((text (replace-regexp-in-string "[ \t]*\n[ \t]*" " " (ag2o-display-text display))))
    (if (and limit (> (length text) limit))
        (concat (substring text 0 (max 1 (1- limit))) "…")
      text)))

(defvar ag2o-display-follow-function #'ag2o-display-visit
  "Function called with a Location plist when a name button is pushed.")

(defun ag2o-display--follow (button)
  (funcall ag2o-display-follow-function (button-get button 'ag2o-definition)))

(define-button-type 'ag2o-definition
  'action #'ag2o-display--follow
  'follow-link t
  'help-echo "mouse-1, RET: go to the definition")

(defun ag2o-display-visit (location)
  "Visit LOCATION, a Location or LocationLink plist."
  (let* ((uri (or (plist-get location :targetUri) (plist-get location :uri)))
         (range (or (plist-get location :targetSelectionRange) (plist-get location :range)))
         (path (ag2o-protocol-uri-path uri)))
    (cond
     (path (let ((window (and (fboundp 'ag2o-infoview-source-window) (ag2o-infoview-source-window))))
             (when window (select-window window))
             (xref-push-marker-stack)
             (find-file path)))
     ((and (fboundp 'ag2o-virtual-document) uri) (ag2o-virtual-document uri))
     (t (user-error "ag2o: cannot open %s" uri)))
    (when range
      (goto-char (ag2o-protocol-point (plist-get range :start))))))

(defun ag2o-display-insert (display &optional prefix indent)
  "Insert DISPLAY at point after PREFIX, with INDENT before later lines.
Return the (START . END) of the inserted lines."
  (let* ((prefix (or prefix ""))
         (indent (or indent ""))
         (text (ag2o-display-text display))
         (lines (split-string text "\n"))
         (start (point))
         ;; Each line's UTF-16 start in TEXT and buffer start.
         (offsets nil)
         (unit 0))
    (let ((first t))
      (dolist (line lines)
        (unless first (insert "\n"))
        (insert (if first prefix indent))
        (push (list unit (point) line) offsets)
        (insert line)
        (setq unit (+ unit (ag2o-protocol-utf16-length line) 1)
              first nil)))
    (setq offsets (nreverse offsets))
    (let ((spans (and (listp display) (plist-get display :spans))))
      (seq-doseq (span spans)
        (let ((face (cdr (assoc (plist-get span :kind) ag2o-display-faces)))
              (from (plist-get span :start))
              (to (plist-get span :end))
              (definition (plist-get span :definition)))
          (when (and face (numberp from) (numberp to))
            (dolist (entry offsets)
              (let* ((line-unit (nth 0 entry))
                     (line-point (nth 1 entry))
                     (line (nth 2 entry))
                     (line-end (+ line-unit (ag2o-protocol-utf16-length line)))
                     (lo (max from line-unit))
                     (hi (min to line-end)))
                (when (< lo hi)
                  (let ((beg (+ line-point (ag2o-protocol-char-offset line (- lo line-unit))))
                        (end (+ line-point (ag2o-protocol-char-offset line (- hi line-unit)))))
                    (add-face-text-property beg end face)
                    (when definition
                      (make-text-button beg end 'type 'ag2o-definition
                                        'ag2o-definition definition
                                        'face nil)
                      (add-face-text-property beg end face)
                      (add-face-text-property beg end 'link t))))))))))
    (cons start (point))))

(provide 'ag2o_display)
;;; ag2o_display.el ends here
