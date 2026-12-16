;;; ag2o_input.el --- Agda's Unicode input as a quail method -*- lexical-binding: t; -*-

;; Copyright (C) 2026 agda-oxide contributors
;; SPDX-License-Identifier: MIT

;;; Commentary:

;; The input method `ag2o' turns `\to' into `→' and `\bN' into `ℕ' as
;; Agda's own input method does.  Keys with several candidates offer them
;; for cycling.  The table is the server's `ag2o/abbreviations' reply when
;; the server advertises it, otherwise the bundled `abbreviations.json'
;; beside this file.  `ag2o-insert-symbol' picks a symbol by name.

;;; Code:

(require 'quail)
(require 'json)
(require 'ag2o_protocol)

(defconst ag2o-input-directory
  (file-name-directory (or load-file-name buffer-file-name default-directory))
  "The directory this file was loaded from.")

(defun ag2o-input-bundled-file ()
  "The bundled table: beside this file's source, or beside its compiled file."
  (seq-find #'file-readable-p
            (delq nil (list (let ((source (locate-library "ag2o_input.el" t)))
                              (and source (expand-file-name "abbreviations.json" (file-name-directory source))))
                            (expand-file-name "abbreviations.json" ag2o-input-directory)))))

(defvar ag2o-input-table nil
  "The table in use: (LEADER . ENTRIES), each entry (KEY . CANDIDATES).")

(defun ag2o-input-parse (json)
  "The (LEADER . ENTRIES) of a parsed ag2o/abbreviations JSON plist."
  (let ((leader (or (plist-get json :leader) "\\"))
        (first (plist-get json :abbreviations))
        (candidates (make-hash-table :test #'eq))
        (entries nil))
    (let ((more (plist-get json :candidates)))
      (while more
        (puthash (car more) (cadr more) candidates)
        (setq more (cddr more))))
    (while first
      (let* ((key (substring (symbol-name (car first)) 1))
             (more (gethash (car first) candidates))
             (all (if (> (length more) 0) (append more nil) (list (cadr first)))))
        (push (cons key all) entries))
      (setq first (cddr first)))
    (cons leader (nreverse entries))))

(defun ag2o-input-read-bundled ()
  "Read the bundled table, or nil when it is missing."
  (let ((file (ag2o-input-bundled-file)))
    (when file
      (with-temp-buffer
        (let ((coding-system-for-read 'utf-8))
          (insert-file-contents file))
        (ag2o-input-parse (json-parse-buffer :object-type 'plist :array-type 'array))))))

(defun ag2o-input-define (table)
  "Define the `ag2o' input method from TABLE, a (LEADER . ENTRIES)."
  (setq ag2o-input-table table)
  (quail-define-package "ag2o" "UTF-8" "∏" t
                        "Agda's Unicode input: \\to → ∀ …, \\bN ℕ, \\Gl λ."
                        nil t nil nil nil nil nil nil nil nil t)
  (let ((leader (car table)))
    (dolist (entry (cdr table))
      (quail-defrule (concat leader (car entry))
                     (if (cdr (cdr entry)) (vconcat (cdr entry)) (car (cdr entry)))))))

(defun ag2o-input-ensure ()
  "Define the input method from the bundled table unless it exists."
  (unless ag2o-input-table
    (let ((table (ag2o-input-read-bundled)))
      (when table (ag2o-input-define table)))))

(defun ag2o-input-fetch ()
  "Replace the table with the server's when it advertises one."
  (when (ag2o-protocol-supports :abbreviations)
    (ag2o-protocol-request
     "ag2o/abbreviations" nil
     (lambda (result)
       (when (plist-get result :abbreviations)
         (ag2o-input-define (ag2o-input-parse result)))))))

(defun ag2o-input-lookup (key)
  "The candidates of KEY without the leader."
  (ag2o-input-ensure)
  (cdr (assoc key (cdr ag2o-input-table))))

(defun ag2o-input-symbols ()
  "Every symbol with its abbreviations, shortest first, sorted by abbreviation."
  (ag2o-input-ensure)
  (let ((symbols (make-hash-table :test #'equal)) (items nil))
    (dolist (entry (cdr ag2o-input-table))
      (dolist (symbol (cdr entry))
        (puthash symbol (cons (car entry) (gethash symbol symbols)) symbols)))
    (maphash (lambda (symbol keys)
               (push (cons symbol (sort keys (lambda (a b) (or (< (length a) (length b))
                                                              (and (= (length a) (length b)) (string< a b))))))
                     items))
             symbols)
    (sort items (lambda (a b) (string< (cadr a) (cadr b))))))

(defun ag2o-insert-symbol ()
  "Choose a Unicode symbol by its abbreviations and insert it."
  (interactive)
  (let* ((leader (car ag2o-input-table))
         (choices (mapcar (lambda (item)
                            (cons (format "%s  %s" (car item)
                                          (mapconcat (lambda (key) (concat leader key))
                                                     (seq-take (cdr item) 4) " "))
                                  (car item)))
                          (ag2o-input-symbols)))
         (choice (completing-read "Symbol: " choices nil t)))
    (insert (cdr (assoc choice choices)))))

(provide 'ag2o_input)
;;; ag2o_input.el ends here
