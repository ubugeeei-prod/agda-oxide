;;; ag2o_test.el --- Tests of the ag2o Emacs client -*- lexical-binding: t; -*-

;;; Commentary:

;; The suites answer requests with a stub in place of eglot's server.

;;; Code:

(require 'ert)
(require 'cl-lib)
(require 'ag2o)

(defvar ag2o-test--requests nil
  "Requests the stub received, newest first: (METHOD . PARAMS).")

(defvar ag2o-test--handlers nil
  "Alist of METHOD to a function from params to result.")

(defun ag2o-test--capabilities (&rest extension)
  (list :hoverProvider t
        :executeCommandProvider (list :commands ["ag2o.give" "ag2o.inferType"])
        :experimental (list :ag2o (append (list :version 1 :infoview t
                                                :commands ["ag2o.give" "ag2o.refine" "ag2o.caseSplit"
                                                           "ag2o.inferType" "ag2o.normalize"
                                                           "ag2o.goalTypeAndContext"])
                                          extension))))

(defmacro ag2o-test-with-server (capabilities handlers &rest body)
  "Run BODY with a stub server advertising CAPABILITIES answering HANDLERS."
  (declare (indent 2))
  `(let ((ag2o-test--requests nil)
         (ag2o-test--handlers ,handlers)
         (ag2o-protocol-server-function (lambda () 'stub))
         (ag2o-protocol-capabilities-function (lambda (_server) ,capabilities))
         (ag2o-protocol-request-function
          (lambda (_server method params success error sync)
            (push (cons method params) ag2o-test--requests)
            (let ((handler (cdr (assoc method ag2o-test--handlers))))
              (cond (sync (if handler (funcall handler params) (error "Unsupported %s" method)))
                    (handler (funcall success (funcall handler params)))
                    (t (funcall error (list :code -32601))))))))
     ,@body))

(defconst ag2o-test-source
  "module A where\nf : Nat → Nat\nf n = {! suc n !}\ng : Nat\ng = ?\n")

(defmacro ag2o-test-with-buffer (&rest body)
  "Run BODY in an `ag2o-mode' buffer holding `ag2o-test-source'."
  (declare (indent 0))
  `(let ((ag2o-auto-start nil)
         (ag2o-infoview-auto-open nil))
     (with-temp-buffer
       (insert ag2o-test-source)
       (ag2o-mode)
       ,@body)))

(defun ag2o-test--range (line from to)
  (list :start (list :line line :character from) :end (list :line line :character to)))

(defconst ag2o-test-goals
  (vector (list :id "0" :range (ag2o-test--range 2 6 17)
                :type (list :text "Nat" :spans (vector (list :start 0 :end 3 :kind "datatype"
                                                             :definition (list :uri "file:///B.agda"
                                                                               :range (ag2o-test--range 0 5 8)))))
                :context (vector (list :name "n" :type (list :text "Nat") :kind "local")))
          (list :id "1" :range (ag2o-test--range 4 4 5) :type (list :text "Nat") :context [])))

(defun ag2o-test--render (state)
  (with-temp-buffer
    (ag2o-infoview-render state)
    (buffer-string)))

(ert-deftest ag2o-protocol/should-convert-utf16-offsets ()
  (should (= 5 (ag2o-protocol-utf16-length "a𝔹ℕb")))
  (should (= 2 (ag2o-protocol-char-offset "a𝔹ℕb" 3)))
  (should (= 1 (ag2o-protocol-char-offset "a𝔹ℕb" 2)))
  (should (= 4 (ag2o-protocol-char-offset "a𝔹ℕb" 99)))
  (with-temp-buffer
    (insert "x\na𝔹ℕb\n")
    (should (equal '(:line 1 :character 3) (ag2o-protocol-position 5)))
    (should (= 5 (ag2o-protocol-point '(:line 1 :character 3))))
    (should (= (point-max) (ag2o-protocol-point '(:line 9 :character 0))))))

(ert-deftest ag2o-protocol/should-detect-features-and-reject-unknown-versions ()
  (ag2o-test-with-server (ag2o-test--capabilities :abbreviations t) nil
    (should (ag2o-protocol-supports :infoview))
    (should (ag2o-protocol-supports :abbreviations))
    (should (ag2o-protocol-supports "ag2o.give"))
    (should-not (ag2o-protocol-supports "ag2o.auto"))
    (should (ag2o-protocol-has-capability :hoverProvider)))
  (ag2o-test-with-server (list :experimental (list :ag2o (list :version 2 :infoview t))) nil
    (should-not (ag2o-protocol-extension))
    (should-not (ag2o-protocol-supports :infoview))))

(ert-deftest ag2o-display/should-insert-spans-with-faces-and-buttons ()
  (with-temp-buffer
    (ag2o-display-insert (list :text "ℕ → ℕ\nsuc n"
                               :spans (vector (list :start 0 :end 1 :kind "datatype")
                                              (list :start 6 :end 9 :kind "constructor"
                                                    :definition (list :uri "file:///N.agda"))))
                         "⊢ " "  ")
    (should (equal "⊢ ℕ → ℕ\n  suc n" (buffer-string)))
    (should (memq 'font-lock-type-face (ensure-list (get-text-property 3 'face))))
    (let ((button (button-at 13)))
      (should button)
      (should (equal "file:///N.agda" (plist-get (button-get button 'ag2o-definition) :uri)))
      (should (equal "suc" (buffer-substring (button-start button) (button-end button)))))))

(ert-deftest ag2o-infoview/should-render-context-above-the-goal-type ()
  (should (equal (concat "Goal ?0 · 3:7\n  n : Nat\n  m = suc n\n    : Nat\n  "
                         (make-string 24 ?─) "\n  ⊢ Nat\n")
                 (ag2o-test--render
                  (list :goal (list :id "0" :range (ag2o-test--range 2 6 17) :type (list :text "Nat")
                                    :context (vector (list :name "n" :type (list :text "Nat"))
                                                     (list :name "m" :type (list :text "Nat")
                                                           :value (list :text "suc n")))))))))

(ert-deftest ag2o-infoview/should-fold-hidden-entries ()
  (with-temp-buffer
    (let ((ag2o-infoview-show-hidden nil))
      (ag2o-infoview-render (list :goal (list :id "0" :type (list :text "A")
                                              :context (vector (list :name "x" :type (list :text "A"))
                                                               (list :name "y" :type (list :text "B") :hidden t))))))
    (should (string-match-p "⋯ 1 hidden" (buffer-string)))
    (let ((fold (seq-find (lambda (overlay) (overlay-get overlay 'ag2o-fold)) (overlays-in (point-min) (point-max)))))
      (should fold)
      (should (eq 'ag2o-fold (overlay-get fold 'invisible)))
      (should (string-match-p "y : B" (buffer-substring (overlay-start fold) (overlay-end fold)))))))

(ert-deftest ag2o-infoview/should-mark-differences-against-the-previous-goal ()
  (let* ((goal (lambda (type entries) (list :id "0" :type (list :text type) :context (vconcat entries))))
         (before (ag2o-infoview-snapshot (funcall goal "Nat" (list (list :name "a" :type (list :text "Nat"))
                                                                   (list :name "b" :type (list :text "Nat"))))))
         (kinds nil))
    (with-temp-buffer
      (ag2o-infoview-render (list :previous before
                                  :goal (funcall goal "Bool" (list (list :name "a" :type (list :text "Bool"))
                                                                   (list :name "c" :type (list :text "Nat"))))))
      (goto-char (point-min))
      (while (not (eobp))
        (let ((kind (get-text-property (point) 'ag2o-diff)))
          (when kind
            (push (cons (buffer-substring-no-properties (point) (line-end-position)) kind) kinds)))
        (forward-line 1)))
    (should (equal '(("  a : Bool" . changed) ("  c : Nat" . added) ("  b : Nat" . removed) ("  ⊢ Bool" . changed))
                   (nreverse kinds)))))

(ert-deftest ag2o-infoview/should-show-the-servers-previous-goal-type ()
  (let ((text (ag2o-test--render (list :goal (list :id "0" :type (list :text "Bool") :previous (list :text "Nat"))))))
    (should (string-match-p "  ⊢ Bool\n  ⊢ Nat\n" text))))

(ert-deftest ag2o-infoview/should-list-term-result-diagnostics-and-messages ()
  (should (equal (concat "No goal at point · 2 goals\n\nTerm · 1:1\n  : Nat → Nat\n\nNormal form\n  3\n"
                         "\nDiagnostics\n  ✖ 3:4 Unbound x\n    more\n\nMessages\n  ● checked\n")
                 (ag2o-test--render
                  (list :goal-count 2
                        :term (list :range (ag2o-test--range 0 0 1) :type (list :text "Nat → Nat"))
                        :result (list :title "Normal form" :display (list :text "3"))
                        :diagnostics (vector (list :severity 1 :message "Unbound x\nmore"
                                                   :range (ag2o-test--range 2 3 4)))
                        :messages (vector (list :severity 3 :text "checked"))))))
  (should (equal "No goals ✓\n" (ag2o-test--render (list :goal-count 0)))))

(ert-deftest ag2o-infoview/should-list-every-goal-away-from-goals ()
  (with-temp-buffer
    (ag2o-infoview-render (list :goal-count 1 :uri "file:///A.agda"
                                :all-goals (list (list :id "0" :range (ag2o-test--range 4 4 5)
                                                       :type (list :text "Nat → Nat")))))
    (should (equal "No goal at point · 1 goal\n  ?0 : Nat → Nat\n" (buffer-string)))
    (let ((button (button-at (+ (point-min) (length "No goal at point · 1 goal\n  ")))))
      (should button)
      (should (equal "file:///A.agda" (plist-get (button-get button 'ag2o-definition) :uri))))))

(ert-deftest ag2o-commands/should-build-arguments-and-modes ()
  (should (equal (list :command "ag2o.give"
                       :arguments (vector (list :uri "file:///A.agda" :version 3 :goal "0" :expression "suc n")))
                 (ag2o-command-arguments 'give :uri "file:///A.agda" :version 3 :goal "0" :expression "suc n")))
  (should (equal (list :command "ag2o.goalTypeAndContext"
                       :arguments (vector (list :uri "u" :version 1 :goal "2" :mode "normalised")))
                 (ag2o-command-arguments 'goal-type-and-context :uri "u" :version 1 :goal "2"
                                         :expression "ignored" :mode "normalised")))
  (should (equal "normalised" (plist-get (aref (plist-get (ag2o-command-arguments 'normalize :uri "u" :version 1)
                                                         :arguments)
                                                   0)
                                         :mode)))
  (should-not (ag2o-command-mode nil))
  (should (equal "instantiated" (ag2o-command-mode '(4))))
  (should (equal "normalised" (ag2o-command-mode '(16))))
  (should (equal "headNormal" (ag2o-command-mode '(64)))))

(ert-deftest ag2o-goals/should-scan-holes-outside-comments ()
  (with-temp-buffer
    (ag2o-mode)
    (insert "f x = ? -- not ? here\ng = {! suc {! x !} !}\n{- ? -} h = (?)\nk = a?b\n")
    (let ((goals (ag2o-goals-scan)))
      (should (equal '("0" "1" "2") (mapcar (lambda (goal) (plist-get goal :id)) goals)))
      (should (equal '(:line 0 :character 6) (plist-get (plist-get (nth 0 goals) :range) :start)))
      (should (equal '(:line 1 :character 21) (plist-get (plist-get (nth 1 goals) :range) :end)))
      (should (equal '(:line 2 :character 13) (plist-get (plist-get (nth 2 goals) :range) :start))))))

(ert-deftest ag2o-goals/should-decorate-and-navigate-goals ()
  (ag2o-test-with-server (ag2o-test--capabilities)
      (list (cons "ag2o/goals" (lambda (_) (list :version 1 :goals ag2o-test-goals))))
    (ag2o-test-with-buffer
      (ag2o-goals-refresh)
      (should (= 2 (length ag2o-goals)))
      (should (equal " ?2" (ag2o-mode-line)))
      (should (equal '(" ?0 : Nat" " ?1 : Nat")
                     (mapcar (lambda (overlay) (substring-no-properties (overlay-get overlay 'after-string)))
                             (sort (seq-filter (lambda (overlay) (overlay-get overlay 'ag2o-goal))
                                               (overlays-in (point-min) (point-max)))
                                   (lambda (a b) (< (overlay-start a) (overlay-start b)))))))
      (goto-char (point-min))
      (ag2o-next-goal)
      (should (equal "{! suc n !}" (buffer-substring (point) (+ (point) 11))))
      (should (equal "suc n" (ag2o-goal-contents (ag2o-goal-at))))
      (ag2o-next-goal)
      (should (equal "?" (buffer-substring (point) (1+ (point)))))
      (ag2o-next-goal)
      (should (looking-at-p "{!"))
      (ag2o-previous-goal)
      (should (looking-at "?")))))

(ert-deftest ag2o-commands/should-give-the-hole-contents ()
  (ag2o-test-with-server (ag2o-test--capabilities)
      (list (cons "ag2o/goals" (lambda (_) (list :version 1 :goals ag2o-test-goals)))
            (cons "workspace/executeCommand" (lambda (_) (list :applied t))))
    (ag2o-test-with-buffer
      (ag2o-goals-refresh)
      (goto-char (point-min))
      (ag2o-next-goal)
      (forward-char 3)
      (ag2o-give)
      (let ((params (cdr (assoc "workspace/executeCommand" ag2o-test--requests))))
        (should (equal "ag2o.give" (plist-get params :command)))
        (should (equal "suc n" (plist-get (aref (plist-get params :arguments) 0) :expression)))
        (should (equal "0" (plist-get (aref (plist-get params :arguments) 0) :goal)))))))

(ert-deftest ag2o-commands/should-give-a-chosen-proof-search-fill ()
  (ag2o-test-with-server (ag2o-test--capabilities :synthesis t)
      (list (cons "ag2o/goals" (lambda (_) (list :version 1 :goals ag2o-test-goals)))
            (cons "ag2o/fills" (lambda (_) (list :version 1 :fills (vector (list :text "n" :cost 0)
                                                                          (list :text "suc n" :cost 3)))))
            (cons "workspace/executeCommand" (lambda (_) (list :applied t))))
    (ag2o-test-with-buffer
      (ag2o-goals-refresh)
      (goto-char (point-min))
      (ag2o-next-goal)
      (let (offered)
        (cl-letf (((symbol-function 'completing-read)
                   (lambda (_prompt choices &rest _) (setq offered (mapcar #'car choices)) (cadr offered))))
          (ag2o-fills))
        (should (equal '("n  (cost 0)" "suc n  (cost 3)") offered)))
      (let ((argument (aref (plist-get (cdr (assoc "workspace/executeCommand" ag2o-test--requests)) :arguments) 0)))
        (should (equal "suc n" (plist-get argument :expression)))
        (should (equal "0" (plist-get argument :goal))))
      (should-not (ag2o-completion-at-point)))))

(ert-deftest ag2o-commands/should-show-a-query-result-in-the-infoview ()
  (ag2o-test-with-server (ag2o-test--capabilities)
      (list (cons "ag2o/goals" (lambda (_) (list :version 1 :goals ag2o-test-goals)))
            (cons "workspace/executeCommand" (lambda (_) (list :result (list :text "Nat → Nat")))))
    (ag2o-test-with-buffer
      (ag2o-goals-refresh)
      (goto-char (point-min))
      (ag2o-next-goal)
      (ag2o-run 'infer-type :expression "suc")
      (with-current-buffer (ag2o-infoview-buffer)
        (should (string-match-p "Inferred type\n  Nat → Nat" (buffer-string)))))))

(ert-deftest ag2o-infoview/should-follow-point-through-ag2o-infoview ()
  (ag2o-test-with-server (ag2o-test--capabilities)
      (list (cons "ag2o/goals" (lambda (_) (list :version 1 :goals ag2o-test-goals)))
            (cons "ag2o/infoview" (lambda (params)
                                    (list :version 1
                                          :goal (and (= 2 (plist-get (plist-get params :position) :line))
                                                     (aref ag2o-test-goals 0))
                                          :diagnostics [] :messages []))))
    (ag2o-test-with-buffer
      (ag2o-goals-refresh)
      (goto-char (point-min))
      (ag2o-next-goal)
      (ag2o-infoview-update)
      (with-current-buffer (ag2o-infoview-buffer)
        (should (string-prefix-p "Goal ?0 · 3:7\n  n : Nat\n" (buffer-string)))
        (goto-char (point-min))
        (search-forward "⊢ ")
        (should (button-at (point))))
      (should (equal '(:line 2 :character 6)
                     (plist-get (cdr (assoc "ag2o/infoview" ag2o-test--requests)) :position))))))

(ert-deftest ag2o-infoview/should-show-the-previous-type-from-the-goal-list ()
  (let ((listed (vector (append (list :previous (list :text "Bool")) (aref ag2o-test-goals 0)))))
    (ag2o-test-with-server (ag2o-test--capabilities :goalDiffs t)
        (list (cons "ag2o/goals" (lambda (_) (list :version 1 :goals listed)))
              (cons "ag2o/infoview" (lambda (_) (list :version 1 :goal (aref ag2o-test-goals 0)
                                                      :diagnostics [] :messages []))))
      (ag2o-test-with-buffer
        (ag2o-goals-refresh)
        (goto-char (point-min))
        (ag2o-next-goal)
        (ag2o-infoview-update)
        (with-current-buffer (ag2o-infoview-buffer)
          (should (string-match-p "  ⊢ Nat\n  ⊢ Bool\n" (buffer-string))))))))

(ert-deftest ag2o-commands/should-rank-context-completions-by-type ()
  (should (= 0 (ag2o-completion-fit "ℕ" "ℕ")))
  (should (= 1 (ag2o-completion-fit "ℕ → (ℕ → ℕ) → ℕ" "ℕ")))
  (should (= 2 (ag2o-completion-fit "ℕ → Bool" "ℕ")))
  (should (equal '("n" "f" "b")
                 (ag2o-completion-candidates
                  (list :type (list :text "ℕ")
                        :context (vector (list :name "b" :type (list :text "Bool"))
                                         (list :name "f" :type (list :text "Bool → ℕ"))
                                         (list :name "n" :type (list :text "ℕ"))))))))

(ert-deftest ag2o-input/should-translate-abbreviations ()
  (ag2o-input-ensure)
  (should (equal '("→") (seq-take (ag2o-input-lookup "to") 1)))
  (should (equal "ℕ" (car (ag2o-input-lookup "bN"))))
  (ag2o-test-with-buffer
    (erase-buffer)
    (should (equal "ag2o" current-input-method))
    (switch-to-buffer (current-buffer))
    (let ((inhibit-message t))
      (execute-kbd-macro (kbd "f SPC : SPC \\ b N SPC \\ t o SPC \\ b N SPC \\ G l SPC x")))
    (should (equal "f : ℕ → ℕ λ x" (buffer-string)))))

(ert-deftest ag2o-mode/should-bind-only-under-c-c ()
  (let ((own (copy-keymap ag2o-mode-map)))
    (set-keymap-parent own nil)
    (map-keymap (lambda (event _binding)
                  (should (equal event ?\C-c)))
                own))
  (ag2o-test-with-buffer
    (dolist (key '("M-f" "M-b" "C-<right>" "C-<left>" "M-<right>" "M-<left>" "C-a" "C-e" "TAB" "RET" "\\"))
      (should (equal (key-binding (kbd key)) (lookup-key global-map (kbd key)))))
    (goto-char (point-min))
    (forward-line 1)
    (forward-word 1)
    (should (equal "f" (buffer-substring (line-beginning-position) (point))))))

(ert-deftest ag2o-infoview/should-open-the-browser-view-and-send-the-cursor ()
  (let ((notified nil)
        (ag2o-infoview-browser-active nil))
    (ag2o-test-with-server (ag2o-test--capabilities)
        (list (cons "workspace/executeCommand" (lambda (_) nil)))
      (let ((ag2o-protocol-notify-function (lambda (_server method params) (push (cons method params) notified))))
        (ag2o-test-with-buffer
          (should-error (ag2o-open-browser-infoview) :type 'user-error)
          (let ((capabilities (ag2o-test--capabilities)))
            (plist-put (plist-get (plist-get capabilities :experimental) :ag2o) :commands ["ag2o.openInfoview"])
            (let ((ag2o-protocol-capabilities-function (lambda (_server) capabilities)))
              (goto-char (point-min))
              (forward-line 2)
              (ag2o-open-browser-infoview)))
          (should ag2o-infoview-browser-active)
          (should (equal "ag2o.openInfoview"
                         (plist-get (cdr (assoc "workspace/executeCommand" ag2o-test--requests)) :command)))
          (should (equal '(:line 2 :character 0)
                         (plist-get (cdr (assoc "ag2o/cursor" notified)) :position))))))))

(ert-deftest ag2o-mode/should-declare-the-extension-to-the-server ()
  (let* ((process (make-pipe-process :name "ag2o-test" :noquery t))
         (server (make-instance 'ag2o-eglot-server :process process))
         (capabilities (progn (setf (slot-value server 'project) (cons 'transient default-directory))
                              (eglot-client-capabilities server))))
    (unwind-protect
        (progn
          (should (equal '(:version 1) (plist-get (plist-get capabilities :experimental) :ag2o)))
          (should (equal '(:support t) (plist-get (plist-get capabilities :window) :showDocument)))
          (should (plist-get (plist-get capabilities :workspace) :applyEdit)))
      (delete-process process))))

(ert-deftest ag2o-lens/should-show-lenses-above-their-lines ()
  (ag2o-test-with-server (append (list :codeLensProvider (list :resolveProvider :json-false))
                                 (ag2o-test--capabilities))
      (list (cons "textDocument/codeLens"
                  (lambda (_) (vector (list :range (ag2o-test--range 1 0 1) :command (list :title "✓ checks" :command ""))
                                      (list :range (ag2o-test--range 3 0 1) :command (list :title "◯ 1 goals" :command ""))))))
    (ag2o-test-with-buffer
      (ag2o-lens-refresh)
      (let ((shown (mapcar (lambda (overlay)
                             (cons (line-number-at-pos (overlay-start overlay))
                                   (substring-no-properties (overlay-get overlay 'before-string))))
                           (seq-filter (lambda (overlay) (overlay-get overlay 'ag2o-lens))
                                       (overlays-in (point-min) (point-max))))))
        (should (equal '((2 . "✓ checks\n") (4 . "◯ 1 goals\n"))
                       (sort shown (lambda (a b) (< (car a) (car b))))))))))

(provide 'ag2o_test)
;;; ag2o_test.el ends here
