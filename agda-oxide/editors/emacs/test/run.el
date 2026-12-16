;;; run.el --- Byte-compile ag2o and run its tests -*- lexical-binding: t; -*-

;;; Commentary:

;; emacs --batch -Q -l test/run.el
;;
;; Byte-compiles every ag2o file into a temporary directory with warnings
;; as errors, loads the compiled files and runs the ERT suites beside this
;; file.  AG2O names a built `ag2o' executable for the suite that talks to
;; the real server.

;;; Code:

(require 'ert)
(require 'bytecomp)

(defconst ag2o-test-directory (file-name-directory (or load-file-name buffer-file-name)))
(defconst ag2o-test-root (file-name-directory (directory-file-name ag2o-test-directory)))
(defconst ag2o-test-output (make-temp-file "ag2o-elc" t))

(setq byte-compile-error-on-warn t
      byte-compile-dest-file-function
      (lambda (source) (expand-file-name (concat (file-name-nondirectory source) "c") ag2o-test-output)))
(add-to-list 'load-path ag2o-test-output)
(add-to-list 'load-path ag2o-test-root)
(add-to-list 'load-path ag2o-test-directory)

(dolist (name '("ag2o_protocol" "ag2o_display" "ag2o_goals" "ag2o_infoview"
                "ag2o_input" "ag2o_commands" "ag2o_lens" "ag2o"))
  (let ((source (expand-file-name (concat name ".el") ag2o-test-root)))
    (unless (byte-compile-file source)
      (message "byte-compilation failed: %s" source)
      (kill-emacs 1))
    (load (expand-file-name (concat name ".elc") ag2o-test-output) nil t)))

(dolist (file (directory-files ag2o-test-directory t "_test\\.el\\'"))
  (load file nil t))

(ert-run-tests-batch-and-exit)
;;; run.el ends here
