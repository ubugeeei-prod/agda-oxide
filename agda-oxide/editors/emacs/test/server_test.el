;;; server_test.el --- ag2o-mode with the real server -*- lexical-binding: t; -*-

;;; Commentary:

;; Runs only when AG2O names a built `ag2o' executable; the Dune `editors'
;; alias always sets it.

;;; Code:

(require 'ert)
(require 'ag2o)

(defconst ag2o-server-test-source
  "module Server where\n\nopen import Agda.Builtin.Nat using (Nat; suc; zero)\n\ndouble : Nat → Nat\ndouble zero = zero\ndouble (suc n) = suc (suc (double n))\n\nhole : Nat → Nat\nhole n = ?\n")

(defun ag2o-server-test--wait (predicate seconds)
  "Wait up to SECONDS for PREDICATE."
  (let ((deadline (+ (float-time) seconds)))
    (while (and (not (funcall predicate)) (< (float-time) deadline))
      (accept-process-output nil 0.05))
    (funcall predicate)))

(ert-deftest ag2o-server/should-check-hover-and-run-agda-commands ()
  (skip-unless (getenv "AG2O"))
  (let* ((directory (make-temp-file "ag2o-server" t))
         (file (expand-file-name "Server.agda" directory))
         (ag2o-program (list (expand-file-name (getenv "AG2O")) "lsp"))
         (ag2o-infoview-auto-open nil)
         (eglot-sync-connect t))
    (with-temp-file file (insert ag2o-server-test-source))
    (with-current-buffer (find-file-noselect file)
      (unwind-protect
          (progn
            (should (eq major-mode 'ag2o-mode))
            ;; `eglot-ensure' connects from the command loop, which batch
            ;; mode lacks.
            (run-hooks 'post-command-hook)
            (should (ag2o-server-test--wait (lambda () (ag2o-protocol-server)) 20))
            (should (equal 1 (plist-get (ag2o-protocol-extension) :version)))
            (when (ag2o-protocol-supports :abbreviations)
              (should (ag2o-server-test--wait
                       (lambda () (equal "ℕ" (car (ag2o-input-lookup "bN")))) 10)))
            ;; Flymake starts its backends from the command loop too.
            (should (ag2o-server-test--wait (lambda () (flymake-start) (flymake-diagnostics)) 20))
            (should (= 10 (line-number-at-pos (flymake-diagnostic-beg (car (flymake-diagnostics))))))
            (let ((hover (ag2o-protocol-request
                          "textDocument/hover"
                          (list :textDocument (ag2o-protocol-document)
                                :position (list :line 6 :character 22)))))
              (should (string-match-p "Nat → Nat" (format "%s" (plist-get (plist-get hover :contents) :value)))))
            (should (ag2o-protocol-supports :infoview))
            (progn
              (should (ag2o-server-test--wait
                       (lambda () (and (not ag2o-goals-lexical) (= 1 (length ag2o-goals)))) 10))
              (goto-char (point-max))
              (search-backward "?")
              (let ((done nil))
                (ag2o-infoview-update (lambda () (setq done t)))
                (should (ag2o-server-test--wait (lambda () done) 10)))
              (with-current-buffer (ag2o-infoview-buffer)
                (should (string-match-p "n : Nat" (buffer-string)))
                (should (string-match-p "⊢ Nat" (buffer-string))))
              (ag2o-run 'infer-type :expression "double")
              (with-current-buffer (ag2o-infoview-buffer)
                (should (string-match-p "Inferred type\n  Nat → Nat" (buffer-string))))
              (ag2o-run 'give :expression "suc n")
              (should (equal "hole n = suc n"
                             (buffer-substring-no-properties (line-beginning-position) (line-end-position))))))
        (let ((server (ag2o-protocol-server)))
          (when server (ignore-errors (eglot-shutdown server nil 2))))
        (kill-buffer)))))

(provide 'server_test)
;;; server_test.el ends here
