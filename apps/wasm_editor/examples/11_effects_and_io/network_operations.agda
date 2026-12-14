module network_operations where

open import Agda.Builtin.Nat using (Nat; zero; suc; _==_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Network operations as an effect signature with a pure handler.
--
-- The playground's Agda is pure and opens no sockets. A client program is a
-- tree of socket commands: connect, send, receive and close. The handler
-- interprets them over an explicit network: the servers listening at each
-- address, the open connections with their queues of unread replies, and the
-- next connection number. Every server speaks a small key–value protocol over
-- a byte encoding. Proved for every network, address, key and value:
--
-- * the protocol's encoding is decoded back to the message it encodes;
-- * one remote call returns the server's answer to the request;
-- * after a remote PUT, a remote GET of the key returns the value;
-- * pipelined requests on one connection are answered in order;
-- * connecting to an address with no server is refused;
-- * a closed connection cannot send;
-- * the handler respects bind.
--
-- Delivery is reliable and the server answers at once; there is no loss,
-- reordering, or concurrency in this model.

infixr 4 _×_
infixr 5 _++_
infixl 1 _>>=_ _>>_
infix  0 if_then_else_

_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

_++_ : ∀ {A : Set} → List A → List A → List A
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

if_then_else_ : ∀ {A : Set} → Bool → A → A → A
if true  then t else e = t
if false then t else e = e

==-refl : ∀ n → (n == n) ≡ true
==-refl zero    = refl
==-refl (suc n) = ==-refl n

------------------------------------------------------------------------
-- Tables keyed by naturals; the first entry for a key wins.

Table : Set → Set
Table V = List (Nat × V)

lookup : ∀ {V : Set} → Nat → Table V → Maybe V
lookup k []              = nothing
lookup k ((k' , v) ∷ xs) = if k == k' then just v else lookup k xs

remove : ∀ {V : Set} → Nat → Table V → Table V
remove k []              = []
remove k ((k' , v) ∷ xs) = if k == k' then xs else (k' , v) ∷ remove k xs

------------------------------------------------------------------------
-- The protocol: requests and replies, and their encoding as bytes.

Bytes : Set
Bytes = List Nat

data Request : Set where
  PUT : Nat → Nat → Request
  GET : Nat → Request
  DEL : Nat → Request

data Reply : Set where
  ok      : Reply
  found   : Nat → Reply
  missing : Reply
  bad     : Reply

encode : Request → Bytes
encode (PUT k v) = 1 ∷ k ∷ v ∷ []
encode (GET k)   = 2 ∷ k ∷ []
encode (DEL k)   = 3 ∷ k ∷ []

decode : Bytes → Maybe Request
decode (1 ∷ k ∷ v ∷ []) = just (PUT k v)
decode (2 ∷ k ∷ [])     = just (GET k)
decode (3 ∷ k ∷ [])     = just (DEL k)
decode _                = nothing

encodeReply : Reply → Bytes
encodeReply ok        = 0 ∷ []
encodeReply (found v) = 1 ∷ v ∷ []
encodeReply missing   = 2 ∷ []
encodeReply bad       = 3 ∷ []

decodeReply : Bytes → Maybe Reply
decodeReply (0 ∷ [])     = just ok
decodeReply (1 ∷ v ∷ []) = just (found v)
decodeReply (2 ∷ [])     = just missing
decodeReply _            = just bad

decode-encode : ∀ r → decode (encode r) ≡ just r
decode-encode (PUT k v) = refl
decode-encode (GET k)   = refl
decode-encode (DEL k)   = refl

decodeReply-encode : ∀ r → decodeReply (encodeReply r) ≡ just r
decodeReply-encode ok        = refl
decodeReply-encode (found v) = refl
decodeReply-encode missing   = refl
decodeReply-encode bad       = refl

------------------------------------------------------------------------
-- A server is a key–value store; it answers each request and updates its
-- state.

Store : Set
Store = Table Nat

answer : Request → Store → Reply × Store
answer (PUT k v) st = ok , (k , v) ∷ st
answer (GET k)   st with lookup k st
... | just v  = found v , st
... | nothing = missing , st
answer (DEL k)   st = ok , remove k st

-- The server's side of the wire: decode, answer, encode.
serve : Bytes → Store → Bytes × Store
serve bs st with decode bs
... | nothing = encodeReply bad , st
... | just r  = encodeReply (fst (answer r st)) , snd (answer r st)

serve-encode : ∀ r st → serve (encode r) st ≡ (encodeReply (fst (answer r st)) , snd (answer r st))
serve-encode r st rewrite decode-encode r = refl

------------------------------------------------------------------------
-- Client programs: a free monad over socket commands.

data Cmd : Set where
  connect : Nat → Cmd             -- an address
  send    : Nat → Bytes → Cmd     -- a connection and a message
  recv    : Nat → Cmd
  close   : Nat → Cmd

Ret : Cmd → Set
Ret (connect _) = Maybe Nat
Ret (send _ _)  = Bool
Ret (recv _)    = Maybe Bytes
Ret (close _)   = Bool

data Net (A : Set) : Set where
  pure : A → Net A
  step : (c : Cmd) → (Ret c → Net A) → Net A

_>>=_ : ∀ {A B} → Net A → (A → Net B) → Net B
pure a   >>= f = f a
step c k >>= f = step c (λ r → k r >>= f)

_>>_ : ∀ {A B} → Net A → Net B → Net B
m >> n = m >>= λ _ → n

cmd : (c : Cmd) → Net (Ret c)
cmd c = step c pure

------------------------------------------------------------------------
-- The network and the handler.

-- A connection knows its peer and the replies it has not read yet.
record Conn : Set where
  constructor conn
  field
    peer  : Nat
    inbox : List Bytes

record World : Set where
  constructor world
  field
    servers : Table Store
    conns   : Table Conn
    next    : Nat

open World using (servers; conns; next)

-- The fresh connection is recorded once the address is known to listen.
connectTo : Nat → World → Maybe Nat × World
connectTo a (world ss cs n) with lookup a ss
... | nothing = nothing , world ss cs n
... | just _  = just n , world ss ((n , conn a []) ∷ cs) (suc n)

deliver : World → Nat → Nat → List Bytes → Bytes → Maybe Store → Bool × World
deliver w c a q bs nothing = false , w
deliver (world ss cs n) c a q bs (just st) =
  true , world ((a , snd (serve bs st)) ∷ ss)
               ((c , conn a (q ++ fst (serve bs st) ∷ [])) ∷ remove c cs) n

sendOn : World → Nat → Bytes → Maybe Conn → Bool × World
sendOn w c bs nothing = false , w
sendOn w c bs (just (conn a q)) = deliver w c a q bs (lookup a (servers w))

recvOn : World → Nat → Maybe Conn → Maybe Bytes × World
recvOn w c nothing = nothing , w
recvOn w c (just (conn a []))      = nothing , w
recvOn (world ss cs n) c (just (conn a (m ∷ q))) =
  just m , world ss ((c , conn a q) ∷ remove c cs) n

closeOn : World → Nat → Maybe Conn → Bool × World
closeOn w c nothing = false , w
closeOn (world ss cs n) c (just _) = true , world ss (remove c cs) n

perform : (c : Cmd) → World → Ret c × World
perform (connect a) w = connectTo a w
perform (send c bs) w = sendOn w c bs (lookup c (conns w))
perform (recv c)    w = recvOn w c (lookup c (conns w))
perform (close c)   w = closeOn w c (lookup c (conns w))

run : ∀ {A} → Net A → World → A × World
run (pure a)   w = a , w
run (step c k) w = run (k (fst (perform c w))) (snd (perform c w))

run-bind : ∀ {A B} (m : Net A) (f : A → Net B) w →
           run (m >>= f) w ≡ run (f (fst (run m w))) (snd (run m w))
run-bind (pure a)   f w = refl
run-bind (step c k) f w = run-bind (k (fst (perform c w))) f (snd (perform c w))

------------------------------------------------------------------------
-- A remote procedure call: connect, send the encoded request, read the
-- encoded reply, close.

decodeOr : Maybe Bytes → Maybe Reply
decodeOr nothing   = nothing
decodeOr (just bs) = decodeReply bs

exchange : Request → Nat → Net (Maybe Reply)
exchange r c = cmd (send c (encode r)) >> cmd (recv c) >>= λ m → cmd (close c) >> pure (decodeOr m)

callOn : Request → Maybe Nat → Net (Maybe Reply)
callOn r nothing  = pure nothing
callOn r (just c) = exchange r c

call : Nat → Request → Net (Maybe Reply)
call a r = cmd (connect a) >>= callOn r

-- The store an address holds, if a server listens there.
storeAt : Nat → World → Maybe Store
storeAt a w = lookup a (servers w)

-- One call returns the server's answer and moves the server's state on. It
-- leaves the table of connections as it found it.
call-answers : ∀ a r w st → storeAt a w ≡ just st →
  run (call a r) w
  ≡ (just (fst (answer r st)) ,
     world ((a , snd (answer r st)) ∷ servers w) (conns w) (suc (next w)))
call-answers a r (world ss cs n) st listening
  rewrite listening | ==-refl n | listening | serve-encode r st
        | ==-refl n | decodeReply-encode (fst (answer r st)) | ==-refl n | ==-refl n = refl

-- Two connections later, the store's write is visible to a read: PUT k v
-- then GET k returns the value, whatever the server held before.
storeAt-after : ∀ a r st w → storeAt a w ≡ just st →
  storeAt a (snd (run (call a r) w)) ≡ just (snd (answer r st))
storeAt-after a r st w listening
  rewrite call-answers a r w st listening | ==-refl a = refl

put-then-get : ∀ a k v w st → storeAt a w ≡ just st →
  fst (run (call a (PUT k v) >> call a (GET k)) w) ≡ just (found v)
put-then-get a k v w st listening
  rewrite run-bind (call a (PUT k v)) (λ _ → call a (GET k)) w
        | call-answers a (GET k) (snd (run (call a (PUT k v)) w)) ((k , v) ∷ st)
                       (storeAt-after a (PUT k v) st w listening)
        | ==-refl k = refl

------------------------------------------------------------------------
-- Pipelining: two requests sent before either reply is read are answered
-- in the order they were sent.

pipeline : Request → Request → Nat → Net (Maybe Bytes × Maybe Bytes)
pipeline r s c =
  cmd (send c (encode r)) >> cmd (send c (encode s)) >>
  cmd (recv c) >>= λ x → cmd (recv c) >>= λ y → pure (x , y)

in-order : ∀ c a r s w st → lookup c (conns w) ≡ just (conn a []) → storeAt a w ≡ just st →
  fst (run (pipeline r s c) w)
  ≡ (just (encodeReply (fst (answer r st))) ,
     just (encodeReply (fst (answer s (snd (answer r st))))))
in-order c a r s (world ss cs n) st open' listening
  rewrite open' | listening | serve-encode r st | ==-refl c | ==-refl a
        | serve-encode s (snd (answer r st)) | ==-refl c | ==-refl c = refl

------------------------------------------------------------------------
-- Failures.

-- With no server at the address, the connection is refused and the call
-- returns nothing without changing the network.
refused : ∀ a r w → storeAt a w ≡ nothing → run (call a r) w ≡ (nothing , w)
refused a r (world ss cs n) silent rewrite silent = refl

-- After closing a connection that was open, sending on it fails, provided
-- the table held that connection only once.
closed-send : ∀ c bs w x → lookup c (conns w) ≡ just x → lookup c (remove c (conns w)) ≡ nothing →
  fst (run (cmd (close c) >> cmd (send c bs)) w) ≡ false
closed-send c bs (world ss cs n) x open' gone rewrite open' | gone = refl

------------------------------------------------------------------------
-- A computed session with two servers.

net : World
net = world ((80 , []) ∷ (81 , (7 , 49) ∷ []) ∷ []) [] 0

session : Net (Maybe Reply × Maybe Reply × Maybe Reply)
session = call 80 (PUT 1 10) >> call 80 (GET 1) >>= λ x →
          call 81 (GET 7) >>= λ y → call 99 (GET 7) >>= λ z → pure (x , y , z)

session-replies : fst (run session net) ≡ (just (found 10) , just (found 49) , nothing)
session-replies = refl
