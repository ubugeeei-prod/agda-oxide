// The DOM operations the UI libraries use, in the WebIDL subset that
// webidl.generate reads. Signatures follow the DOM and HTML standards;
// variadic, overloaded and union members are left out.

interface EventTarget {
  undefined addEventListener(DOMString type, EventListener callback);
};

interface Event {
  readonly attribute DOMString type;
  readonly attribute EventTarget? target;
  undefined preventDefault();
};

interface Node : EventTarget {
  attribute DOMString? textContent;
  readonly attribute Node? parentNode;
  readonly attribute Node? firstChild;
  readonly attribute Node? nextSibling;
  Node appendChild(Node node);
  Node insertBefore(Node node, Node? child);
  Node removeChild(Node child);
  Node replaceChild(Node node, Node child);
};

interface Element : Node {
  readonly attribute DOMString tagName;
  attribute DOMString id;
  attribute DOMString className;
  DOMString? getAttribute(DOMString qualifiedName);
  undefined setAttribute(DOMString qualifiedName, DOMString value);
  undefined removeAttribute(DOMString qualifiedName);
};

interface HTMLElement : Element {
  attribute boolean hidden;
  undefined focus();
};

interface HTMLInputElement : HTMLElement {
  attribute DOMString value;
  attribute boolean disabled;
};

interface Text : Node {
  attribute DOMString data;
};

interface Document : Node {
  Element createElement(DOMString localName);
  Text createTextNode(DOMString data);
  Element? getElementById(DOMString elementId);
  Element? querySelector(DOMString selectors);
};

interface Window : EventTarget {
  readonly attribute Document document;
  unsigned long setTimeout(EventListener handler, unsigned long timeout);
};
