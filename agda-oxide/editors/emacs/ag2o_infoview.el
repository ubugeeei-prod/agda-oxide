;;; ag2o_infoview.el --- The *ag2o-info* buffer -*- lexical-binding: t; -*-

;; Copyright (C) 2026 agda-oxide contributors
;; SPDX-License-Identifier: MIT

;;; Commentary:

;; The infoview follows point in an Agda buffer.  It shows the goal at
;; point with its context above the turnstile, the term type at point,
;; diagnostics, messages and the last query result.  Names with a
;; definition are buttons.  Context entries that changed since the goal's
;; previous state are highlighted, hidden entries fold away, and TAB on a
;; section header folds the section.

;;; Code:

(require 'cl-lib)
(require 'ag2o_protocol)
(require 'ag2o_display)
(require 'ag2o_goals)

(defcustom ag2o-infoview-buffer-name "*ag2o-info*"
  "The name of the infoview buffer."
  :type 'string
  :group 'ag2o)

(defcustom ag2o-infoview-delay 0.1
  "Seconds of idle time before the infoview follows point."
  :type 'number
  :group 'ag2o)

(defcustom ag2o-infoview-auto-open t
  "Whether the infoview opens when an Agda buffer is visited."
  :type 'boolean
  :group 'ag2o)

(defcustom ag2o-infoview-diff t
  "Whether the infoview marks what changed in a goal."
  :type 'boolean
  :group 'ag2o)

(defcustom ag2o-infoview-show-hidden nil
  "Whether hidden context entries start unfolded."
  :type 'boolean
  :group 'ag2o)

(defvar ag2o-infoview--state nil
  "The plist the infoview shows.")
(defvar ag2o-infoview--source nil
  "The Agda buffer the infoview describes.")
(defvar ag2o-infoview--history (make-hash-table :test #'equal)
  "For each goal key, (SHOWN . BASE) snapshots for differences.")
(defvar ag2o-infoview--timer nil)
(defvar ag2o-infoview--generation 0)
(defvar ag2o-infoview-browser-active nil
  "Non-nil once the browser infoview is open; point is then sent as `ag2o/cursor'.")
(defvar ag2o-infoview--dismissed nil
  "Non-nil after the user closed the infoview; it then opens only on request.")

;;;; Rendering

(defun ag2o-infoview--position-label (range)
  (let ((start (plist-get range :start)))
    (if start
        (format "%d:%d" (1+ (plist-get start :line)) (1+ (plist-get start :character)))
      "")))

(defun ag2o-infoview-snapshot (goal)
  "The id, type text and entry texts of GOAL, for differences."
  (list :id (plist-get goal :id)
        :type (ag2o-display-text (plist-get goal :type))
        :entries (mapcar (lambda (entry)
                           (cons (plist-get entry :name)
                                 (concat (ag2o-display-text (plist-get entry :type)) "\0"
                                         (ag2o-display-text (plist-get entry :value)))))
                         (plist-get goal :context))))

(defun ag2o-infoview--mark (start end kind)
  (let ((face (pcase kind ('added 'ag2o-diff-added-face) ('removed 'ag2o-diff-removed-face)
                (_ 'ag2o-diff-changed-face)))
        (sign (pcase kind ('added "+ ") ('removed "- ") (_ "~ "))))
    (add-face-text-property start end face t)
    (put-text-property start end 'ag2o-diff kind)
    (put-text-property start end 'line-prefix (propertize sign 'face face))))

(defun ag2o-infoview--header (text)
  (unless (bobp) (insert "\n"))
  (insert (propertize text 'face 'ag2o-header-face 'ag2o-section t) "\n"))

(defun ag2o-infoview--fold (start end &optional closed)
  "Make START to END a section body that TAB on the line before folds."
  (when (< start end)
    (let ((overlay (make-overlay start end)))
      (overlay-put overlay 'ag2o-fold t)
      (overlay-put overlay 'invisible (and closed 'ag2o-fold))
      overlay)))

(defun ag2o-infoview--entry (goal entry before)
  (let* ((name (or (plist-get entry :name) "_"))
         (lead (concat "  " name))
         (pad (make-string (length lead) ?\s))
         (start (point)))
    (if (plist-get entry :value)
        (progn (ag2o-display-insert (plist-get entry :value) (concat lead " = ") (concat pad "   "))
               (insert "\n")
               (ag2o-display-insert (plist-get entry :type) (concat pad " : ") (concat pad "   ")))
      (ag2o-display-insert (plist-get entry :type) (concat lead " : ") (concat pad "   ")))
    (add-face-text-property (+ start 2) (+ start 2 (length name)) 'font-lock-variable-name-face)
    (put-text-property start (point) 'ag2o-entry (list :name name :goal (plist-get goal :id)))
    (when before
      (let ((now (concat (ag2o-display-text (plist-get entry :type)) "\0"
                         (ag2o-display-text (plist-get entry :value))))
            (old (assoc name (plist-get before :entries))))
        (cond ((null old) (ag2o-infoview--mark start (point) 'added))
              ((not (equal (cdr old) now)) (ag2o-infoview--mark start (point) 'changed)))))
    (insert "\n")))

(defun ag2o-infoview--goal (goal before)
  (insert (propertize (format "Goal ?%s · %s" (plist-get goal :id)
                              (ag2o-infoview--position-label (plist-get goal :range)))
                      'face 'ag2o-header-face 'ag2o-section t)
          "\n")
  (let ((visible nil) (hidden nil))
    (seq-doseq (entry (plist-get goal :context))
      (if (ag2o-protocol-true-p (plist-get entry :hidden)) (push entry hidden) (push entry visible)))
    (dolist (entry (nreverse visible)) (ag2o-infoview--entry goal entry before))
    (when hidden
      (insert (propertize (format "  ⋯ %d hidden\n" (length hidden)) 'face 'ag2o-hidden-face 'ag2o-section t))
      (let ((start (point)))
        (dolist (entry (nreverse hidden)) (ag2o-infoview--entry goal entry before))
        (ag2o-infoview--fold start (point) (not ag2o-infoview-show-hidden))))
    (when before
      (let ((names (mapcar (lambda (entry) (plist-get entry :name)) (plist-get goal :context))))
        (dolist (old (plist-get before :entries))
          (unless (member (car old) names)
            (let ((start (point)))
              (insert "  " (car old) " : " (car (split-string (cdr old) "\0")))
              (ag2o-infoview--mark start (point) 'removed)
              (insert "\n")))))))
  (insert (propertize (concat "  " (make-string 24 ?─)) 'face 'shadow) "\n")
  (let* ((start (point))
         (region (ag2o-display-insert (plist-get goal :type) "  ⊢ " "    ")))
    (add-face-text-property (+ start 2) (+ start 3) 'ag2o-turnstile-face)
    (cond
     ((and before (not (equal (plist-get before :type) (ag2o-display-text (plist-get goal :type)))))
      (ag2o-infoview--mark (car region) (cdr region) 'changed))
     ((and ag2o-infoview-diff (plist-get goal :previous)
           (not (equal (ag2o-display-text (plist-get goal :previous))
                       (ag2o-display-text (plist-get goal :type)))))
      (ag2o-infoview--mark (car region) (cdr region) 'changed)
      (insert "\n")
      (let ((old (ag2o-display-insert (plist-get goal :previous) "  ⊢ " "    ")))
        (ag2o-infoview--mark (car old) (cdr old) 'removed))))
    (insert "\n"))
  (dolist (section (list (cons "Constraints" (plist-get goal :constraints))
                         (cons "Boundary" (plist-get goal :boundary))))
    (when (> (length (cdr section)) 0)
      (ag2o-infoview--header (car section))
      (let ((start (point)))
        (seq-doseq (display (cdr section))
          (ag2o-display-insert display "  " "    ")
          (insert "\n"))
        (ag2o-infoview--fold start (point) (> (length (cdr section)) 8))))))

(defun ag2o-infoview--severity (severity)
  (pcase severity
    (1 (propertize "✖" 'face 'error))
    (2 (propertize "▲" 'face 'warning))
    (4 (propertize "○" 'face 'shadow))
    (_ (propertize "●" 'face 'success))))

(defun ag2o-infoview--all-goals (goals uri)
  "Insert Agda's list of all GOALS, each a button to its hole in URI."
  (dolist (listed goals)
    (let ((label (format "?%s" (plist-get listed :id)))
          (start (point)))
      (ag2o-display-insert (plist-get listed :type) (concat "  " label " : ")
                           (make-string (+ (length label) 5) ?\s))
      (when uri
        (make-text-button (+ start 2) (+ start 2 (length label)) 'type 'ag2o-definition
                          'ag2o-definition (list :uri uri :range (plist-get listed :range))
                          'face 'ag2o-goal-face))
      (insert "\n"))))

(defun ag2o-infoview--no-goal (state)
  "Insert what STATE says when no goal is at point."
  (let ((count (plist-get state :goal-count)))
    (cond
     ((eq (plist-get state :supported) 'no)
      (insert (propertize "ag2o: the server offers no infoview; showing hover\n" 'face 'ag2o-hidden-face)))
     ((eql count 0)
      (insert (propertize "No goals ✓\n" 'face 'ag2o-header-face)))
     (count
      (insert (propertize (format "No goal at point · %d goal%s\n" count (if (= count 1) "" "s"))
                          'face 'ag2o-hidden-face))
      (ag2o-infoview--all-goals (plist-get state :all-goals) (plist-get state :uri)))
     (t (insert (propertize "No goal at point\n" 'face 'ag2o-hidden-face))))))

(defun ag2o-infoview--section (title display first rest)
  "Insert TITLE and DISPLAY, whose lines start with FIRST, then with REST."
  (ag2o-infoview--header title)
  (ag2o-display-insert display first rest)
  (insert "\n"))

(defun ag2o-infoview--diagnostics (diagnostics)
  "Insert the DIAGNOSTICS with their severities and positions."
  (when (> (length diagnostics) 0)
    (ag2o-infoview--header "Diagnostics")
    (seq-doseq (diagnostic diagnostics)
      (ag2o-display-insert (or (plist-get diagnostic :message) "")
                           (format "  %s %s " (ag2o-infoview--severity (or (plist-get diagnostic :severity) 1))
                                   (ag2o-infoview--position-label (plist-get diagnostic :range)))
                           "    ")
      (insert "\n"))))

(defun ag2o-infoview--messages (messages)
  "Insert the checker's MESSAGES with their severities."
  (when (> (length messages) 0)
    (ag2o-infoview--header "Messages")
    (seq-doseq (message messages)
      (ag2o-display-insert (or (plist-get message :text) "")
                           (format "  %s " (ag2o-infoview--severity (or (plist-get message :severity) 3)))
                           "    ")
      (insert "\n"))))

(defun ag2o-infoview-render (state)
  "Insert STATE, a plist of infoview fields, into the current buffer.
STATE holds `:goal', `:term', `:diagnostics' and `:messages' as the
protocol sends them, and the client's `:result', `:hover', `:previous',
`:goal-count', `:all-goals', `:uri' and `:supported'."
  (let ((goal (plist-get state :goal))
        (before (and ag2o-infoview-diff (plist-get state :previous)))
        (term (plist-get state :term))
        (hover (plist-get state :hover))
        (result (plist-get state :result)))
    (when (and before goal (not (equal (plist-get before :id) (plist-get goal :id))))
      (setq before nil))
    (if goal
        (ag2o-infoview--goal goal before)
      (ag2o-infoview--no-goal state))
    (when (and term (plist-get term :type))
      (ag2o-infoview--section
       (concat "Term · " (ag2o-infoview--position-label (plist-get term :range)))
       (plist-get term :type) "  : " "    "))
    (when (and hover (not (string-empty-p hover)))
      (ag2o-infoview--section "Hover" hover "  " "  "))
    (when result
      (ag2o-infoview--section (or (plist-get result :title) "Result")
                              (plist-get result :display) "  " "  "))
    (ag2o-infoview--diagnostics (plist-get state :diagnostics))
    (ag2o-infoview--messages (plist-get state :messages))))

;;;; The buffer

(defvar ag2o-infoview-mode-map
  (let ((map (make-sparse-keymap)))
    (define-key map (kbd "TAB") #'ag2o-infoview-toggle-section)
    (define-key map (kbd "c") #'ag2o-infoview-case-split)
    (define-key map (kbd "g SPC") #'ag2o-infoview-give)
    (define-key map (kbd "H") #'ag2o-infoview-toggle-hidden)
    (define-key map (kbd "n") #'forward-button)
    (define-key map (kbd "p") #'backward-button)
    map)
  "Keymap of the infoview buffer.")

(define-derived-mode ag2o-infoview-mode special-mode "ag2o-info"
  "The ag2o infoview.
\\{ag2o-infoview-mode-map}"
  (setq-local truncate-lines nil)
  (setq-local word-wrap t)
  (add-to-invisibility-spec 'ag2o-fold))

(defun ag2o-infoview-buffer ()
  "The infoview buffer, created on first use."
  (or (get-buffer ag2o-infoview-buffer-name)
      (with-current-buffer (get-buffer-create ag2o-infoview-buffer-name)
        (ag2o-infoview-mode)
        (current-buffer))))

(defun ag2o-infoview--previous (goal)
  "The previous distinct snapshot of GOAL, which persists until it changes."
  (when (and goal ag2o-infoview-diff)
    (let* ((key (concat (or (plist-get ag2o-infoview--state :uri) "") "#" (format "%s" (plist-get goal :id))))
           (entry (gethash key ag2o-infoview--history))
           (now (ag2o-infoview-snapshot goal)))
      (cond ((null entry) (puthash key (cons now nil) ag2o-infoview--history) nil)
            ((equal (car entry) now) (cdr entry))
            (t (puthash key (cons now (car entry)) ag2o-infoview--history) (car entry))))))

(defun ag2o-infoview-draw ()
  "Render the infoview state into the infoview buffer."
  (let ((state (copy-sequence ag2o-infoview--state)))
    (setq state (plist-put state :previous (ag2o-infoview--previous (plist-get state :goal))))
    (with-current-buffer (ag2o-infoview-buffer)
      (let ((inhibit-read-only t))
        (remove-overlays)
        (erase-buffer)
        (ag2o-infoview-render state)
        (goto-char (point-min))))))

(defun ag2o-infoview-open ()
  "Show the infoview beside the current window without selecting it."
  (interactive)
  (setq ag2o-infoview--dismissed nil)
  (let ((buffer (ag2o-infoview-buffer)))
    (unless (get-buffer-window buffer)
      (display-buffer buffer '((display-buffer-reuse-window display-buffer-in-side-window)
                               (side . right) (window-width . 0.38))))
    (when (and (derived-mode-p 'ag2o-mode) (called-interactively-p 'any))
      (ag2o-infoview-update))))

(defun ag2o-infoview-close ()
  "Close the infoview window."
  (interactive)
  (setq ag2o-infoview--dismissed t)
  (let ((window (get-buffer-window ag2o-infoview-buffer-name)))
    (when window (delete-window window))))

(defun ag2o-infoview-toggle ()
  "Open or close the infoview."
  (interactive)
  (if (get-buffer-window ag2o-infoview-buffer-name)
      (ag2o-infoview-close)
    (ag2o-infoview-open)
    (when (derived-mode-p 'ag2o-mode) (ag2o-infoview-update))))

(defun ag2o-infoview-source-window ()
  "A window showing the buffer the infoview describes."
  (and (buffer-live-p ag2o-infoview--source) (get-buffer-window ag2o-infoview--source)))

(defun ag2o-infoview-show-result (title display)
  "Show the query result DISPLAY under TITLE until point leaves the goal."
  (setq ag2o-infoview--state
        (plist-put ag2o-infoview--state :result (list :title title :display display)))
  (ag2o-infoview-open)
  (ag2o-infoview-draw))

(defun ag2o-infoview-current-goal ()
  "The goal the infoview shows, with its context."
  (plist-get ag2o-infoview--state :goal))

(defun ag2o-infoview--fallback (buffer done)
  (let* ((point (point))
         (line (line-number-at-pos point t))
         (diagnostics (cl-loop for diagnostic in (flymake-diagnostics (line-beginning-position) (line-end-position))
                               collect (list :severity (pcase (flymake-diagnostic-type diagnostic)
                                                         (:error 1) (:warning 2) (_ 3))
                                             :message (flymake-diagnostic-text diagnostic)
                                             :range (list :start (list :line (1- line) :character 0)))))
         (state (list :goal (ag2o-goal-at point) :diagnostics diagnostics
                      :supported (and (ag2o-protocol-server) 'no))))
    (if (not (ag2o-protocol-has-capability :hoverProvider))
        (funcall done state)
      (ag2o-protocol-request
       "textDocument/hover" (list :textDocument (ag2o-protocol-document) :position (ag2o-protocol-position point))
       (lambda (result)
         (when (buffer-live-p buffer)
           (let* ((contents (plist-get result :contents))
                  (text (cond ((stringp contents) contents)
                              ((plist-get contents :value))
                              (t nil))))
             (funcall done (plist-put state :hover text)))))
       (lambda (_error) (funcall done state))))))

(defun ag2o-infoview--with-previous (buffer goal)
  "GOAL with the `previous' type the goal list of BUFFER carries for it.
The server's `goalDiffs' sends it in `ag2o/goals'."
  (let ((listed (and goal (not (plist-get goal :previous))
                     (seq-find (lambda (candidate) (equal (plist-get candidate :id) (plist-get goal :id)))
                               (buffer-local-value 'ag2o-goals buffer)))))
    (if (and listed (plist-get listed :previous))
        (append (list :previous (plist-get listed :previous)) goal)
      goal)))

(defun ag2o-infoview-update (&optional done)
  "Query the infoview for point and redraw, then call DONE."
  (let* ((buffer (current-buffer))
         (generation (cl-incf ag2o-infoview--generation))
         (previous-goal (plist-get ag2o-infoview--state :goal))
         (apply-reply
          (lambda (reply)
            (when (= generation ag2o-infoview--generation)
              (let* ((goal (ag2o-infoview--with-previous buffer (plist-get reply :goal)))
                     (uri (with-current-buffer buffer (ag2o-protocol-uri)))
                     (same (and goal previous-goal (equal (plist-get goal :id) (plist-get previous-goal :id))
                                (equal uri (plist-get ag2o-infoview--state :uri)))))
                (setq ag2o-infoview--source buffer
                      ag2o-infoview--state
                      (list :uri uri
                            :goal goal
                            :term (plist-get reply :term)
                            :diagnostics (plist-get reply :diagnostics)
                            :messages (plist-get reply :messages)
                            :hover (plist-get reply :hover)
                            :supported (plist-get reply :supported)
                            :goal-count (with-current-buffer buffer
                                          (and (not ag2o-goals-lexical) (length ag2o-goals)))
                            :all-goals (with-current-buffer buffer
                                         (and (not ag2o-goals-lexical) ag2o-goals))
                            :result (and same (plist-get ag2o-infoview--state :result))))
                (ag2o-infoview-draw)
                (when done (funcall done)))))))
    (if (and (ag2o-protocol-server) (ag2o-protocol-supports :infoview))
        (ag2o-protocol-request
         "ag2o/infoview" (list :textDocument (ag2o-protocol-document) :position (ag2o-protocol-position))
         apply-reply
         (lambda (_error) (ag2o-infoview--fallback buffer apply-reply)))
      (ag2o-infoview--fallback buffer apply-reply))))

(defun ag2o-infoview-schedule ()
  "Update the infoview after `ag2o-infoview-delay' of idle time."
  (when (timerp ag2o-infoview--timer) (cancel-timer ag2o-infoview--timer))
  (let ((buffer (current-buffer)))
    (setq ag2o-infoview--timer
          (run-with-idle-timer
           ag2o-infoview-delay nil
           (lambda ()
             (when (and (buffer-live-p buffer) (eq (current-buffer) buffer))
               (when ag2o-infoview-browser-active
                 (ag2o-infoview-send-cursor))
               (when (and ag2o-infoview-auto-open (not ag2o-infoview--dismissed))
                 (ag2o-infoview-open))
               (when (get-buffer-window ag2o-infoview-buffer-name)
                 (ag2o-infoview-update))))))))

(defun ag2o-infoview-send-cursor ()
  "Tell the server's browser infoview where point is."
  (ag2o-protocol-notify "ag2o/cursor" (list :textDocument (ag2o-protocol-document)
                                            :position (ag2o-protocol-position))))

(defun ag2o-open-browser-infoview ()
  "Open the infoview that `ag2o lsp' serves, in a browser or an xwidget.
The server answers with `window/showDocument'; point then follows."
  (interactive)
  (unless (ag2o-protocol-supports "ag2o.openInfoview")
    (user-error "ag2o: this server does not serve the browser infoview"))
  (ag2o-protocol-request "workspace/executeCommand"
                         (list :command "ag2o.openInfoview"
                               :arguments (vector (list :uri (ag2o-protocol-uri)
                                                        :version (ag2o-protocol-version)))))
  (setq ag2o-infoview-browser-active t)
  (ag2o-infoview-send-cursor))

;;;; Commands in the infoview

(defun ag2o-infoview-toggle-section ()
  "Fold or unfold the section after the header at point."
  (interactive)
  (let* ((end (line-end-position))
         (overlay (seq-find (lambda (overlay) (overlay-get overlay 'ag2o-fold))
                            (overlays-in end (min (point-max) (+ end 2))))))
    (if (not overlay)
        (forward-button 1 t t t)
      (let ((closed (overlay-get overlay 'invisible)))
        (overlay-put overlay 'invisible (if closed nil 'ag2o-fold))))))

(defun ag2o-infoview-toggle-hidden ()
  "Show or hide hidden context entries."
  (interactive)
  (setq ag2o-infoview-show-hidden (not ag2o-infoview-show-hidden))
  (ag2o-infoview-draw))

(defun ag2o-infoview--with-entry (command)
  (let ((entry (get-text-property (point) 'ag2o-entry))
        (window (ag2o-infoview-source-window)))
    (unless entry (user-error "ag2o: no context entry at point"))
    (unless window (user-error "ag2o: the goal's buffer is not visible"))
    (with-selected-window window
      (let ((goal (or (seq-find (lambda (goal) (equal (plist-get goal :id) (plist-get entry :goal))) ag2o-goals)
                      (list :id (plist-get entry :goal)))))
        (funcall command goal (plist-get entry :name))))))

(defun ag2o-infoview-case-split ()
  "Case split the goal on the context variable at point."
  (interactive)
  (ag2o-infoview--with-entry (lambda (goal name) (ag2o-run 'case-split :goal goal :expression name))))

(defun ag2o-infoview-give ()
  "Give the context entry at point to its goal."
  (interactive)
  (ag2o-infoview--with-entry (lambda (goal name) (ag2o-run 'give :goal goal :expression name))))

(declare-function ag2o-run "ag2o_commands")

(provide 'ag2o_infoview)
;;; ag2o_infoview.el ends here
