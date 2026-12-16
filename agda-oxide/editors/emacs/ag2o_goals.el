;;; ag2o_goals.el --- Goals of an Agda buffer -*- lexical-binding: t; -*-

;; Copyright (C) 2026 agda-oxide contributors
;; SPDX-License-Identifier: MIT

;;; Commentary:

;; Fetches the goals of the buffer with `ag2o/goals', finds the goal at
;; point, moves between goals, and marks each hole with an overlay showing
;; its type.  Without the protocol extension the holes come from a lexical
;; scan and carry no type.

;;; Code:

(require 'ag2o_protocol)
(require 'ag2o_display)

(defcustom ag2o-goal-show-types t
  "Whether each goal shows its type after the hole."
  :type 'boolean
  :group 'ag2o)

(defcustom ag2o-goal-type-width 60
  "The longest goal type shown after a hole, in characters."
  :type 'integer
  :group 'ag2o)

(defvar-local ag2o-goals nil
  "The goals of the buffer: a list of Goal plists.")

(defvar-local ag2o-goals-lexical nil
  "Non-nil when `ag2o-goals' came from the lexical scan.")

(defvar-local ag2o-goals-version nil
  "The document version `ag2o-goals' describes.")

(defvar-local ag2o-goals--overlays nil)

(defvar ag2o-goals-changed-hook nil
  "Hook run in the source buffer after its goals change.")

;;;; Lexical scan

(defun ag2o-goals-scan ()
  "Find the holes of the buffer lexically: `?' alone and `{! … !}'.
Comments are skipped.  Return Goal plists numbered in source order."
  (let ((goals nil) (index 0))
    (save-excursion
      (save-restriction
        (widen)
        (goto-char (point-min))
        (while (re-search-forward "{!\\|\\(?:^\\|[[:space:](){}]\\)\\(\\?\\)\\(?:$\\|[[:space:](){}]\\)" nil t)
          (let* ((question (match-beginning 1))
                 (start (or question (match-beginning 0)))
                 (state (save-excursion (syntax-ppss start))))
            (unless (nth 4 state)
              (let ((end (if question
                             (1+ question)
                           (ag2o-goals--hole-end (match-end 0)))))
                (when end
                  (push (list :id (number-to-string index)
                              :range (list :start (ag2o-protocol-position start)
                                           :end (ag2o-protocol-position end)))
                        goals)
                  (setq index (1+ index))
                  (goto-char end))))
            (when question (goto-char (1+ question)))))))
    (nreverse goals)))

(defun ag2o-goals--hole-end (from)
  "The point after the `!}' closing a hole whose `{!' ends at FROM."
  (save-excursion
    (goto-char from)
    (let ((depth 1))
      (while (and (> depth 0) (re-search-forward "{!\\|!}" nil t))
        (setq depth (if (equal (match-string 0) "{!") (1+ depth) (1- depth))))
      (and (= depth 0) (point)))))

;;;; Queries

(defun ag2o-goal-region (goal)
  "The (START . END) of GOAL in the current buffer."
  (ag2o-protocol-range-region (plist-get goal :range)))

(defun ag2o-goal-at (&optional point)
  "The goal containing POINT or point, ends included."
  (let ((point (or point (point))))
    (seq-find (lambda (goal)
                (let ((region (ag2o-goal-region goal)))
                  (and (<= (car region) point) (<= point (cdr region)))))
              ag2o-goals)))

(defun ag2o-goal-contents (goal)
  "The text inside GOAL: the server's contents or the text in `{! !}'."
  (let ((contents (plist-get goal :contents)))
    (if (stringp contents)
        (string-trim contents)
      (let* ((region (ag2o-goal-region goal))
             (text (buffer-substring-no-properties (car region) (cdr region))))
        (if (string-match "\\`{!\\(\\(?:.\\|\n\\)*\\)!}\\'" text)
            (string-trim (match-string 1 text))
          "")))))

;;;; Overlays

(defun ag2o-goals--decorate ()
  (mapc #'delete-overlay ag2o-goals--overlays)
  (setq ag2o-goals--overlays nil)
  (dolist (goal ag2o-goals)
    (let* ((region (ag2o-goal-region goal))
           (overlay (make-overlay (car region) (cdr region) nil t nil)))
      (overlay-put overlay 'face 'ag2o-goal-face)
      (overlay-put overlay 'ag2o-goal goal)
      (overlay-put overlay 'evaporate t)
      (overlay-put overlay 'help-echo (format "?%s" (plist-get goal :id)))
      (when ag2o-goal-show-types
        (overlay-put overlay 'after-string
                     (concat (propertize (format " ?%s" (plist-get goal :id)) 'face 'ag2o-goal-face)
                             (if (plist-get goal :type)
                                 (propertize (concat " : " (ag2o-display-one-line (plist-get goal :type)
                                                                                 ag2o-goal-type-width))
                                             'face 'ag2o-goal-type-face)
                               ""))))
      (push overlay ag2o-goals--overlays))))

(defun ag2o-goals--store (goals version lexical)
  (setq ag2o-goals (append goals nil)
        ag2o-goals-version version
        ag2o-goals-lexical lexical)
  (ag2o-goals--decorate)
  (run-hooks 'ag2o-goals-changed-hook))

(defun ag2o-goals-refresh (&optional callback)
  "Fetch the goals of the buffer, then call CALLBACK with them."
  (let ((buffer (current-buffer)))
    (if (not (and (ag2o-protocol-server) (ag2o-protocol-supports :infoview)))
        (progn (ag2o-goals--store (ag2o-goals-scan) nil t)
               (when callback (funcall callback ag2o-goals)))
      (ag2o-protocol-request
       "ag2o/goals" (list :textDocument (ag2o-protocol-document))
       (lambda (result)
         (when (buffer-live-p buffer)
           (with-current-buffer buffer
             (ag2o-goals--store (plist-get result :goals) (plist-get result :version) nil)
             (when callback (funcall callback ag2o-goals)))))
       (lambda (_error)
         (when (buffer-live-p buffer)
           (with-current-buffer buffer
             (ag2o-goals--store (ag2o-goals-scan) nil t)
             (when callback (funcall callback ag2o-goals)))))))))

;;;; Navigation

(defun ag2o-goals--starts ()
  (sort (mapcar (lambda (goal) (car (ag2o-goal-region goal))) ag2o-goals) #'<))

(defun ag2o-next-goal ()
  "Move to the next goal, wrapping around."
  (interactive)
  (let ((starts (ag2o-goals--starts)))
    (unless starts (user-error "ag2o: no goals"))
    (push-mark nil t)
    (goto-char (or (seq-find (lambda (start) (> start (point))) starts) (car starts)))))

(defun ag2o-previous-goal ()
  "Move to the previous goal, wrapping around."
  (interactive)
  (let ((starts (reverse (ag2o-goals--starts))))
    (unless starts (user-error "ag2o: no goals"))
    (push-mark nil t)
    (goto-char (or (seq-find (lambda (start) (< start (point))) starts) (car starts)))))

(defun ag2o-goals-label (goal)
  "A one-line description of GOAL for pickers."
  (let ((start (car (ag2o-goal-region goal))))
    (format "?%s  %d:%d%s" (plist-get goal :id)
            (line-number-at-pos start t)
            (save-excursion (goto-char start) (1+ (current-column)))
            (if (plist-get goal :type)
                (concat "  : " (ag2o-display-one-line (plist-get goal :type) 72))
              ""))))

(defun ag2o-goto-goal ()
  "Choose a goal of the buffer and move to it."
  (interactive)
  (unless ag2o-goals (user-error "ag2o: no goals"))
  (let* ((choices (mapcar (lambda (goal) (cons (ag2o-goals-label goal) goal)) ag2o-goals))
         (choice (completing-read "Goal: " choices nil t)))
    (push-mark nil t)
    (goto-char (car (ag2o-goal-region (cdr (assoc choice choices)))))))

(provide 'ag2o_goals)
;;; ag2o_goals.el ends here
