;;; ag2o_commands.el --- Agda interaction commands for ag2o -*- lexical-binding: t; -*-

;; Copyright (C) 2026 agda-oxide contributors
;; SPDX-License-Identifier: MIT

;;; Commentary:

;; Give, refine, case split, infer, normalize, auto and the goal's type
;; and context, each sent as an `ag2o.*' command with
;; `workspace/executeCommand'.  Edit commands apply through eglot's
;; handling of `workspace/applyEdit'; query commands show their result in
;; the infoview.  Also: a completion-at-point function offering the goal's
;; context ranked by type, an eldoc function for goals, and a transient
;; menu of every command.

;;; Code:

(require 'cl-lib)
(require 'transient)
(require 'ag2o_protocol)
(require 'ag2o_display)
(require 'ag2o_goals)
(require 'ag2o_infoview)

(defconst ag2o-command-specs
  '((give :command "ag2o.give" :expression required :prompt "Give: " :edit t)
    (refine :command "ag2o.refine" :expression optional :edit t)
    (case-split :command "ag2o.caseSplit" :expression required :prompt "Split on: " :edit t)
    (elaborate-and-give :command "ag2o.elaborateAndGive" :expression required
                        :prompt "Elaborate and give: " :edit t)
    (auto :command "ag2o.auto" :expression optional :edit t)
    (solve-one :command "ag2o.solveOne" :expression none :edit t)
    (infer-type :command "ag2o.inferType" :expression required :prompt "Infer type of: "
                :title "Inferred type")
    (normalize :command "ag2o.normalize" :expression required :prompt "Normalize: "
               :title "Normal form" :mode "normalised")
    (goal-type-and-context :command "ag2o.goalTypeAndContext" :expression none
                           :title "Goal type and context"))
  "How each command takes its expression and reports its result.
`required' prompts when the hole is empty; `optional' sends the hole's
contents when present; `none' sends none.  Every command needs a goal.")

(defun ag2o-command-mode (prefix)
  "The display mode for the raw PREFIX argument, as Agda's C-u counts."
  (pcase (prefix-numeric-value prefix)
    (4 "instantiated")
    (16 "normalised")
    (64 "headNormal")
    (_ nil)))

(defun ag2o-command-arguments (name &rest request)
  "The `workspace/executeCommand' params for NAME with REQUEST fields.
REQUEST holds `:uri', `:version', `:goal', `:expression', `:mode' and
optionally `:command'."
  (let* ((spec (cdr (assq name ag2o-command-specs)))
         (argument (list :uri (plist-get request :uri) :version (plist-get request :version)))
         (expression (plist-get request :expression))
         (mode (or (plist-get request :mode) (plist-get spec :mode))))
    (when (plist-get request :goal)
      (setq argument (plist-put argument :goal (format "%s" (plist-get request :goal)))))
    (when (and (not (eq (plist-get spec :expression) 'none)) expression (not (string-empty-p expression)))
      (setq argument (plist-put argument :expression expression)))
    (when mode
      (setq argument (plist-put argument :mode mode)))
    (list :command (or (plist-get request :command) (plist-get spec :command))
          :arguments (vector argument))))

(defun ag2o--command-name (spec)
  (let ((command (plist-get spec :command)) (fallback (plist-get spec :fallback)))
    (cond ((ag2o-protocol-supports command) command)
          ((and fallback (ag2o-protocol-supports fallback)) fallback)
          (t (user-error "ag2o: %s is not offered by this server" command)))))

(defun ag2o--finish (name result)
  (let ((spec (cdr (assq name ag2o-command-specs))))
    (if (plist-get spec :edit)
        (progn
          (when (eq (plist-get result :applied) :json-false)
            (message "ag2o: %s" (or (plist-get result :failureReason) "the edit was not applied")))
          (ag2o-goals-refresh (lambda (_goals) (ag2o-infoview-schedule))))
      (let ((display (plist-get result :result)))
        (when display
          (ag2o-infoview-show-result (plist-get spec :title) display))))))

(cl-defun ag2o-run (name &key goal expression mode)
  "Run the interaction command NAME on GOAL or the goal at point.
EXPRESSION overrides the hole's contents; MODE is the display mode."
  (let* ((spec (cdr (assq name ag2o-command-specs)))
         (goal (or goal (ag2o-goal-at) (user-error "ag2o: place point in a goal")))
         (command (ag2o--command-name spec))
         (expression (or expression
                         (and (not (eq (plist-get spec :expression) 'none)) (ag2o-goal-contents goal)))))
    (when (and (eq (plist-get spec :expression) 'required) (string-empty-p (or expression "")))
      (setq expression (read-string (plist-get spec :prompt))))
    (let ((params (ag2o-command-arguments name
                                          :uri (ag2o-protocol-uri) :version (progn (ag2o-protocol-flush)
                                                                                    (ag2o-protocol-version))
                                          :goal (plist-get goal :id) :expression expression
                                          :mode mode :command command)))
      (condition-case failure
          (ag2o--finish name (ag2o-protocol-request "workspace/executeCommand" params))
        (jsonrpc-error
         (message "ag2o: %s" (or (alist-get 'jsonrpc-error-message (cdr failure)) failure)))))))

(defmacro ag2o--define-command (name key-doc)
  "Define the interactive command `ag2o-NAME' documented by KEY-DOC."
  `(defun ,(intern (format "ag2o-%s" name)) (&optional prefix)
     ,(format "%s at the goal at point.\nWith PREFIX, use Agda's display mode for that many C-u." key-doc)
     (interactive "P")
     (ag2o-run ',name :mode (ag2o-command-mode prefix))))

(ag2o--define-command give "Give the hole's expression")
(ag2o--define-command refine "Refine the goal with the hole's expression")
(ag2o--define-command case-split "Case split on the hole's variables")
(ag2o--define-command elaborate-and-give "Elaborate and give the hole's expression")
(ag2o--define-command auto "Give the cheapest fill the proof search checked")
(ag2o--define-command solve-one "Give the goal's only checked fill")

(defun ag2o-fills ()
  "Choose one of the checked fills of the goal at point and give it.
The fills come from `ag2o/fills'; the chosen one goes through `ag2o.give'."
  (interactive)
  (unless (ag2o-protocol-supports :synthesis)
    (user-error "ag2o: this server offers no proof search"))
  (let* ((goal (or (ag2o-goal-at) (user-error "ag2o: place point in a goal")))
         (reply (ag2o-protocol-request "ag2o/fills" (list :textDocument (ag2o-protocol-document)
                                                         :position (ag2o-protocol-position))))
         (fills (append (plist-get reply :fills) nil)))
    (if (null fills)
        (message "ag2o: %s" (or (plist-get reply :error)
                                (and (ag2o-protocol-true-p (plist-get reply :exhausted)) "the search budget ran out")
                                "no checked fill"))
      (let* ((choices (mapcar (lambda (fill) (cons (format "%s  (cost %s)" (plist-get fill :text) (plist-get fill :cost))
                                                   fill))
                              fills))
             (choice (completing-read (format "Fill ?%s: " (plist-get goal :id)) choices nil t)))
        (ag2o-run 'give :goal goal :expression (plist-get (cdr (assoc choice choices)) :text))))))
(ag2o--define-command infer-type "Infer the type of an expression")
(ag2o--define-command normalize "Normalize an expression")
(ag2o--define-command goal-type-and-context "Show the goal's type and context")

(defun ag2o-load ()
  "Refresh the goals and the infoview of the buffer."
  (interactive)
  (save-buffer)
  (ag2o-goals-refresh
   (lambda (goals)
     (ag2o-infoview-open)
     (ag2o-infoview-update)
     (message "ag2o: %d goal%s" (length goals) (if (= (length goals) 1) "" "s")))))

;;;; Completion and eldoc

(defun ag2o--arrow-parts (text)
  "TEXT split at top-level `→'."
  (let ((parts nil) (depth 0) (start 0) (index 0) (length (length text)))
    (while (< index length)
      (let ((char (aref text index)))
        (cond ((memq char '(?\( ?\{ ?\[)) (setq depth (1+ depth)))
              ((memq char '(?\) ?\} ?\])) (setq depth (max 0 (1- depth))))
              ((and (= depth 0) (eq char ?→))
               (push (string-trim (substring text start index)) parts)
               (setq start (1+ index)))))
      (setq index (1+ index)))
    (nreverse (cons (string-trim (substring text start)) parts))))

(defun ag2o-completion-fit (entry-type goal-type)
  "0 when ENTRY-TYPE is GOAL-TYPE, 1 when it returns it, otherwise 2."
  (let ((wanted (string-trim goal-type)))
    (cond ((equal (string-trim entry-type) wanted) 0)
          ((let ((parts (ag2o--arrow-parts entry-type)))
             (and (> (length parts) 1) (equal (car (last parts)) wanted)))
           1)
          (t 2))))

(defun ag2o-completion-candidates (goal)
  "Context names of GOAL, best fitting first, with their types attached."
  (let* ((goal-type (ag2o-display-text (plist-get goal :type)))
         (index 0)
         (ranked (mapcar (lambda (entry)
                           (setq index (1+ index))
                           (list (ag2o-completion-fit (ag2o-display-text (plist-get entry :type)) goal-type)
                                 index entry))
                         (plist-get goal :context))))
    (mapcar (lambda (item)
              (propertize (plist-get (nth 2 item) :name)
                          'ag2o-type (ag2o-display-one-line (plist-get (nth 2 item) :type) 60)))
            (sort ranked (lambda (a b) (or (< (car a) (car b))
                                           (and (= (car a) (car b)) (< (cadr a) (cadr b)))))))))

(defun ag2o--goal-with-context (goal)
  (let ((shown (ag2o-infoview-current-goal)))
    (if (and shown (equal (plist-get shown :id) (plist-get goal :id)) (plist-get shown :context))
        shown
      goal)))

(defun ag2o-completion-at-point ()
  "Complete names from the context of the goal at point.
A server with `synthesis' completes goals itself, through eglot."
  (let ((goal (and (not (and (ag2o-protocol-server) (ag2o-protocol-supports :synthesis)))
                    (ag2o-goal-at))))
    (when (and goal (plist-get (ag2o--goal-with-context goal) :context))
      (let* ((bounds (or (bounds-of-thing-at-point 'symbol) (cons (point) (point))))
             (candidates (ag2o-completion-candidates (ag2o--goal-with-context goal))))
        (list (car bounds) (cdr bounds) candidates
              :exclusive 'no
              :annotation-function (lambda (name) (concat " : " (get-text-property 0 'ag2o-type name)))
              :company-kind (lambda (_) 'variable)
              :display-sort-function #'identity)))))

(defun ag2o-eldoc (callback &rest _)
  "Report the goal at point to eldoc through CALLBACK."
  (let ((goal (ag2o-goal-at)))
    (when (and goal (plist-get goal :type))
      (funcall callback (concat (propertize (format "?%s" (plist-get goal :id)) 'face 'ag2o-goal-face)
                                " : " (ag2o-display-one-line (plist-get goal :type)))
               :thing (format "?%s" (plist-get goal :id)))
      t)))

;;;; Menu

(transient-define-prefix ag2o-menu ()
  "Every ag2o command."
  [["Goal"
    ("SPC" "give" ag2o-give)
    ("r" "refine" ag2o-refine)
    ("c" "case split" ag2o-case-split)
    ("m" "elaborate and give" ag2o-elaborate-and-give)
    ("a" "auto" ag2o-auto)
    ("s" "solve" ag2o-solve-one)
    ("p" "choose a fill" ag2o-fills)]
   ["Inspect"
    ("," "type and context" ag2o-goal-type-and-context)
    ("d" "infer type" ag2o-infer-type)
    ("n" "normalize" ag2o-normalize)
    ("i" "infoview" ag2o-infoview-toggle)
    ("w" "browser infoview" ag2o-open-browser-infoview)]
   ["Move"
    ("f" "next goal" ag2o-next-goal :transient t)
    ("b" "previous goal" ag2o-previous-goal :transient t)
    ("?" "choose goal" ag2o-goto-goal)
    ("l" "load" ag2o-load)
    ("u" "insert symbol" ag2o-insert-symbol)]])

(declare-function ag2o-insert-symbol "ag2o_input")

(provide 'ag2o_commands)
;;; ag2o_commands.el ends here
