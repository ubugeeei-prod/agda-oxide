;;; ag2o_protocol.el --- The ag2o LSP extension over eglot -*- lexical-binding: t; -*-

;; Copyright (C) 2026 agda-oxide contributors
;; SPDX-License-Identifier: MIT

;;; Commentary:

;; Sends `ag2o/' requests through the buffer's eglot server, detects the
;; features it advertises under `capabilities.experimental.ag2o', and
;; converts between buffer positions and LSP's UTF-16 positions.  Every
;; request goes through `ag2o-protocol-request-function' so tests can
;; answer without a server.

;;; Code:

(require 'cl-lib)
(require 'eglot)
(require 'jsonrpc)
(require 'seq)
(require 'url-util)

;; Eglot asks before applying a server's edit unless these are nil.  Emacs
;; 29 reads the first, later versions the second.
(defvar eglot-confirm-server-initiated-edits)
(defvar eglot-confirm-server-edits)

(defconst ag2o-protocol-versions '(1)
  "The `ag2o' protocol versions this client understands.")

(defvar ag2o-protocol-request-function #'ag2o-protocol--jsonrpc
  "Function sending a request: (SERVER METHOD PARAMS SUCCESS ERROR SYNC).
With SYNC it returns the result and signals on error; otherwise it calls
SUCCESS or ERROR with the reply.")

(defvar ag2o-protocol-notify-function
  (lambda (server method params) (jsonrpc-notify server (intern (concat ":" method)) params))
  "Function sending a notification: (SERVER METHOD PARAMS).")

(defvar ag2o-protocol-capabilities-function #'ag2o-protocol--server-capabilities
  "Function returning the capabilities plist of a server.")

(defvar ag2o-protocol-server-function #'ag2o-protocol--current-server
  "Function returning the buffer's language server or nil.")

;;;; Positions

(defun ag2o-protocol-utf16-length (string)
  "The number of UTF-16 code units in STRING."
  (let ((units 0))
    (mapc (lambda (char) (setq units (+ units (if (> char #xFFFF) 2 1)))) string)
    units))

(defun ag2o-protocol-char-offset (string units)
  "The character index in STRING at UTF-16 offset UNITS, clamped.
An offset inside a surrogate pair rounds down."
  (let ((index 0) (seen 0) (length (length string)))
    (while (and (< index length)
                (<= (+ seen (if (> (aref string index) #xFFFF) 2 1)) units))
      (setq seen (+ seen (if (> (aref string index) #xFFFF) 2 1))
            index (1+ index)))
    index))

(defun ag2o-protocol-position (&optional point)
  "The LSP position plist of POINT, or of point."
  (save-excursion
    (when point (goto-char point))
    (list :line (1- (line-number-at-pos nil t))
          :character (ag2o-protocol-utf16-length
                      (buffer-substring-no-properties (line-beginning-position) (point))))))

(defun ag2o-protocol-point (position)
  "The buffer point of the LSP POSITION plist, clamped to the buffer."
  (save-excursion
    (save-restriction
      (widen)
      (goto-char (point-min))
      (let ((missing (forward-line (plist-get position :line))))
        (if (> missing 0)
            (point-max)
          (let ((line (buffer-substring-no-properties (point) (line-end-position))))
            (+ (point) (ag2o-protocol-char-offset line (plist-get position :character)))))))))

(defun ag2o-protocol-range-region (range)
  "The (START . END) points of the LSP RANGE plist."
  (cons (ag2o-protocol-point (plist-get range :start))
        (ag2o-protocol-point (plist-get range :end))))

;;;; URIs

(defun ag2o-protocol-uri (&optional buffer)
  "The file URI of BUFFER, or of the current buffer."
  (let ((file (buffer-file-name (or buffer (current-buffer)))))
    (when file
      (concat "file://" (url-hexify-string (expand-file-name file) url-path-allowed-chars)))))

(defun ag2o-protocol-uri-path (uri)
  "The local path of the file URI, or nil for another scheme."
  (when (and (stringp uri) (string-prefix-p "file://" uri))
    (let ((path (url-unhex-string (substring uri (length "file://")))))
      (decode-coding-string path 'utf-8))))

(defun ag2o-protocol-document ()
  "The text document identifier of the current buffer."
  (list :uri (ag2o-protocol-uri)))

;;;; Server

(defun ag2o-protocol--current-server ()
  (and (fboundp 'eglot-current-server) (eglot-current-server)))

(defun ag2o-protocol-server ()
  "The language server of the current buffer, or nil."
  (funcall ag2o-protocol-server-function))

(defun ag2o-protocol--server-capabilities (server)
  (and server (slot-value server 'capabilities)))

(defun ag2o-protocol-capabilities (&optional server)
  "The capabilities plist of SERVER, or of the buffer's server."
  (let ((server (or server (ag2o-protocol-server))))
    (and server (funcall ag2o-protocol-capabilities-function server))))

(defun ag2o-protocol-extension (&optional server)
  "The `experimental.ag2o' plist of SERVER when its version is known."
  (let* ((experimental (plist-get (ag2o-protocol-capabilities server) :experimental))
         (extension (and (listp experimental) (plist-get experimental :ag2o))))
    (when (and (listp extension) (memq (plist-get extension :version) ag2o-protocol-versions))
      extension)))

(defun ag2o-protocol-true-p (value)
  "Whether the JSON VALUE is true."
  (and value (not (eq value :json-false)) (not (eq value :false))))

(defun ag2o-protocol-supports (feature &optional server)
  "Whether SERVER advertises FEATURE, a keyword or a command name."
  (let ((extension (ag2o-protocol-extension server)))
    (cond
     ((null extension) nil)
     ((keywordp feature) (ag2o-protocol-true-p (plist-get extension feature)))
     (t (or (seq-contains-p (plist-get extension :commands) feature #'equal)
            (seq-contains-p (plist-get (plist-get (ag2o-protocol-capabilities server)
                                                  :executeCommandProvider)
                                       :commands)
                            feature #'equal))))))

(defun ag2o-protocol-has-capability (name &optional server)
  "Whether SERVER advertises the standard capability NAME, a keyword."
  (ag2o-protocol-true-p (plist-get (ag2o-protocol-capabilities server) name)))

(defun ag2o-protocol-version ()
  "The document version eglot last sent for the current buffer."
  (or (bound-and-true-p eglot--versioned-identifier) 0))

(defun ag2o-protocol-flush ()
  "Send the buffer's pending changes before a request."
  (when (and (fboundp 'eglot--signal-textDocument/didChange) (bound-and-true-p eglot--managed-mode))
    (eglot--signal-textDocument/didChange)))

(defun ag2o-protocol--jsonrpc (server method params success error sync)
  ;; jsonrpc names a method by a keyword; a string would be sent as none.
  (setq method (intern (concat ":" method)))
  (if sync
      (with-suppressed-warnings ((obsolete eglot-confirm-server-initiated-edits))
        (let ((eglot-confirm-server-initiated-edits nil)
              (eglot-confirm-server-edits nil))
          (jsonrpc-request server method params :timeout 30)))
    (jsonrpc-async-request server method params
                           :success-fn success
                           :error-fn error
                           :timeout 30)))

(defun ag2o-protocol-request (method params &optional success error)
  "Send METHOD with PARAMS to the buffer's server.
With SUCCESS, answer asynchronously by calling SUCCESS with the result
or ERROR with the error; otherwise return the result."
  (let ((server (ag2o-protocol-server)))
    (unless server
      (user-error "ag2o: no language server manages this buffer"))
    (ag2o-protocol-flush)
    (funcall ag2o-protocol-request-function server method params
             success (or error #'ignore) (null success))))

(defun ag2o-protocol-notify (method params)
  "Send the notification METHOD with PARAMS to the buffer's server, if any."
  (let ((server (ag2o-protocol-server)))
    (when server
      (funcall ag2o-protocol-notify-function server method params))))

(provide 'ag2o_protocol)
;;; ag2o_protocol.el ends here
