import Tamarin.DSL
import Tamarin.Proofs
import TamarinShared.Sorted
import TamarinShared.ProtocolProofs.EquationModel
import TamarinShared.ProtocolProofs.GroundBindings
import TamarinShared.ProtocolProofs.GroundActions
import TamarinShared.ProtocolProofs.GroundReduction
import TamarinShared.ProtocolProofs.GroundFreshness

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
open Tamarin.DSL

theory Ghash
begin

// Eric Rescorla, TLS 1.3, directional record nonces and traffic secret updates.
// https://www.rfc-editor.org/rfc/rfc9846.html#section-4.7.3
// https://www.rfc-editor.org/rfc/rfc9846.html#section-5.3
// https://www.rfc-editor.org/rfc/rfc9846.html#section-7.2
// https://www.rfc-editor.org/rfc/rfc9846.html#appendix-F.2
// David McGrew and John Viega, GCM. Morris Dworkin, SP 800-38D, Algorithms 2, 4 and 5.
// Section 8 and Appendix A state the nonce uniqueness requirement and the
// forgery that follows from a repeated nonce, after Joux, Reference [5].
// https://csrc.nist.gov/pubs/sp/800/38/d/final
// Hanno Böck, Aaron Zauner, Sean Devlin, Juraj Somorovsky and Philipp
// Jovanovic, Nonce-Disrespecting Adversaries, WOOT 2016, Section 3.1.
// https://eprint.iacr.org/2016/475

functions:
  client/0, server/0, zero/0, succ/1, encode/1, initial/2 [private],
  update/1, writeKey/1, writeIV/1, privateBlock/2 [private],
  fieldXor/2, nilblock/0, textPad/2, tagPad/2, multiplier/1,
  mul/2, toField/1, lengths/0
// Built-in XOR gives ACUN for fieldXor. GHASH linearity would put that same
// operator in a user equation for mul.
// XOR forms the nonce from the write IV and sequence number
// and masks the plaintext and tag.
equations:
  // The operation fieldXor is associative and commutative.
  fieldXor(fieldXor(a,b),c) = fieldXor(a,fieldXor(b,c)),
  fieldXor(a,b) = fieldXor(b,a),
  // Each block is its own inverse. The all-zero block is neutral.
  fieldXor(a,nilblock()) = a,
  fieldXor(a,a) = nilblock(),
  // Multiplication by the GHASH subkey h preserves XOR and zero.
  mul(h,fieldXor(a,b)) = fieldXor(mul(h,a),mul(h,b)),
  mul(h,nilblock()) = nilblock(),
  // GHASH reads each 16-byte block as the field element with the same bits.
  // Addition in GF(2^128) is that bitwise XOR, so the reading is additive.
  toField(fieldXor(a,b)) = fieldXor(toField(a),toField(b))

// A completed handshake installs sending and receiving states for each direction.
rule Connect:
  [ Fr(~cid), In($c), In($s) ]
  --[ Connected(~cid,$c,$s), Installed(~cid,client(),writeKey(initial(~cid,client()))),
      Installed(~cid,server(),writeKey(initial(~cid,server()))) ]->
  [ Write(~cid,client(),initial(~cid,client()),zero()),
    Write(~cid,server(),initial(~cid,server()),zero()),
    Read(~cid,client(),initial(~cid,client()),zero()),
    Read(~cid,server(),initial(~cid,server()),zero()), Out(~cid) ]

// Send and Choose encrypt one block. The three send rules share a counter
// and authenticate a header, a ciphertext and a fixed length block.
rule Send:
  let
    k = writeKey(x)
    v = fieldXor(writeIV(x),encode(n))
    m = privateBlock(x,n)
    c = fieldXor(m,textPad(k,v))
    h = multiplier(k)
    body = mul(h,fieldXor(mul(h,toField(a)),toField(c)))
    t = fieldXor(mul(h,fieldXor(body,lengths())),tagPad(k,v))
  in
  [ Write(s,d,x,n), In(a) ]
  --[ Wrote(s,d,k,n,v,m), Sent(s,d,k,n,v,a,m,c,t), Protected(s,d,k,n,v,m) ]->
  [ Write(s,d,x,succ(n)), Out(encode(n)), Out(c), Out(t) ]

// A KeyUpdate is a chosen public plaintext. Ready records the next
// counter so that only the most recent send can authorize a key change.
rule Choose:
  let
    k = writeKey(x)
    v = fieldXor(writeIV(x),encode(n))
    c = fieldXor(m,textPad(k,v))
    h = multiplier(k)
    body = mul(h,fieldXor(mul(h,toField(a)),toField(c)))
    t = fieldXor(mul(h,fieldXor(body,lengths())),tagPad(k,v))
  in
  [ Write(s,d,x,n), In(a), In(m) ]
  --[ Wrote(s,d,k,n,v,m), Sent(s,d,k,n,v,a,m,c,t), Chosen(s,d,k,n,v,m) ]->
  [ Write(s,d,x,succ(n)), Ready(s,d,x,succ(n),m),
    Out(encode(n)), Out(c), Out(t) ]

// We also let the adversary choose both inputs to GHASH before the length
// block. Tag computes the implied plaintext locally. This additional service
// models the tag calculation in SP 800-38D, Algorithm 4. TLS omits it.
rule Tag:
  let
    k = writeKey(x)
    v = fieldXor(writeIV(x),encode(n))
    m = fieldXor(c,textPad(k,v))
    h = multiplier(k)
    body = mul(h,fieldXor(mul(h,toField(a)),toField(c)))
    t = fieldXor(mul(h,fieldXor(body,lengths())),tagPad(k,v))
  in
  [ Write(s,d,x,n), In(a), In(c) ]
  --[ Wrote(s,d,k,n,v,m), Sent(s,d,k,n,v,a,m,c,t), Tagged(s,d,k,n,v,m) ]->
  [ Write(s,d,x,succ(n)), Out(encode(n)), Out(t) ]

// The receiver computes the nonce from its own next sequence number.
// The adversary supplies the header, ciphertext and tag. The receiver
// combines the two weighted contributions before adding the length block.
rule Receive:
  let
    k = writeKey(x)
    v = fieldXor(writeIV(x),encode(n))
    h = multiplier(k)
    body = fieldXor(mul(h,mul(h,toField(a))),mul(h,toField(c)))
    t = fieldXor(mul(h,fieldXor(body,lengths())),tagPad(k,v))
    m = fieldXor(c,textPad(k,v))
  in
  [ Read(s,d,x,n), In(a), In(c), In(t) ]
  --[ Accepted(s,d,k,n,v,a,m,c,t) ]->
  [ Read(s,d,x,succ(n)), Checked(s,d,x,n,v,a,c,t) ]

// A key change erases only this endpoint's copy of the old secret.
// The two copies for direction d can be revealed independently.
rule Rotate:
  [ Write(s,d,x,n), Ready(s,d,x,n,'key_update') ]
  --[ Erased(s,d,x,writeKey(x)), Installed(s,d,writeKey(update(x))) ]->
  [ Write(s,d,update(x),zero()) ]

rule Reveal:
  [ Write(s,d,x,n) ]
  --[ Exposed(s,d,x) ]->
  [ Write(s,d,x,n), Out(x) ]

// Advance only on a KeyUpdate in the most recently accepted record.
// The new key has its own sequence number starting at zero.
rule Advance:
  let
    k = writeKey(x)
    c = fieldXor('key_update',textPad(k,v))
  in
  [ Read(s,d,x,succ(n)), Checked(s,d,x,n,v,a,c,t) ]
  --[ Advanced(s,d,x,update(x)), ReadErased(s,d,x,k) ]->
  [ Read(s,d,update(x),zero()) ]

rule RevealRead:
  [ Read(s,d,x,n) ]
  --[ ReadExposed(s,d,x) ]->
  [ Read(s,d,x,n), Out(x) ]

// SP 800-38D §8 forbids two authenticated encryptions under one key with the
// same nonce. Repeat is the sender that leaves its counter alone, as in the
// HTTPS servers scanned by Böck, Zauner, Devlin, Somorovsky and Jovanovic.
// It authenticates another chosen header and ciphertext at the nonce the next
// send will use. It emits Sent, so every tag it releases still has a send,
// and Repeated, which marks the reuse. Its plaintext stays implicit, so no
// keystream becomes public.
rule Repeat:
  let
    k = writeKey(x)
    v = fieldXor(writeIV(x),encode(n))
    m = fieldXor(c,textPad(k,v))
    h = multiplier(k)
    body = mul(h,fieldXor(mul(h,toField(a)),toField(c)))
    t = fieldXor(mul(h,fieldXor(body,lengths())),tagPad(k,v))
  in
  [ Write(s,d,x,n), In(a), In(c) ]
  --[ Sent(s,d,k,n,v,a,m,c,t), Repeated(s,d,k) ]->
  [ Write(s,d,x,n), Out(encode(n)), Out(t) ]

// Rotation requires an earlier KeyUpdate encrypted under the old key.
lemma sentUpdate:
  all-traces "All s d x k #i. Erased(s,d,x,k) @i ==>
    Ex n #j. Chosen(s,d,k,n,fieldXor(writeIV(x),encode(n)),'key_update') @j & #j < #i"

// RFC 9846 §4.7.3 requires the receiver to accept a KeyUpdate under the
// preceding key before accepting a record under the new key.
lemma updateOrder:
  all-traces "All s d k n v a m c t #i. Accepted(s,d,k,n,v,a,m,c,t) @i ==>
    k = writeKey(initial(s,d)) |
    (Ex y r w b u #j #l.
      Accepted(s,d,writeKey(y),r,w,b,'key_update',fieldXor('key_update',textPad(writeKey(y),w)),u) @j &
      Advanced(s,d,y,update(y)) @l & #j < #l & #l < #i & k = writeKey(update(y)))"

// Each record uses an earlier key installation in the same direction.
lemma installation:
  all-traces "All s d k n v m #i. Wrote(s,d,k,n,v,m) @i ==>
    (Ex #j. Installed(s,d,k) @j & #j < #i)"

lemma uniqueNonce:
  all-traces "All s d k n v m q b r z #i #j.
    Wrote(s,d,k,n,v,m) @i & Wrote(q,b,k,r,v,z) @j ==> #i = #j"

// RFC 9846 Appendix F.2 requires confidentiality. With chosen records and
// reveals at either endpoint, knowledge requires an earlier reveal in
// this connection and direction.
lemma recordSecrecy:
  all-traces "All s d k n v m #i #j.
    Protected(s,d,k,n,v,m) @i & (K(m) @j | K(k) @j) ==>
    Ex y #h. #h < #j & (Exposed(s,d,y) @h | ReadExposed(s,d,y) @h)"

// RFC 9846 §7.2 recommends deleting the old secret and keys. The adversary
// can reveal either endpoint's current secret. A reveal after that endpoint's
// erasure gives no exception, even if the other endpoint has yet to update.
lemma erasedKey:
  all-traces "All s d x k #i #j.
    (Erased(s,d,x,k) @i | ReadErased(s,d,x,k) @i) & (K(x) @j | K(k) @j) ==>
    Ex y #h. #h < #j &
      ((Exposed(s,d,y) @h & (All z #r. Erased(s,d,z,k) @r ==> #h < #r)) |
       (ReadExposed(s,d,y) @h & (All z #r. ReadErased(s,d,z,k) @r ==> #h < #r)))"

// RFC 9846 Appendix F.2 concerns old records after a key change. An active
// adversary must reveal a secret before knowledge and before the corresponding
// endpoint erases its copy. The two endpoints need not update together.
lemma forwardSecrecy:
  all-traces "All s d x k n v m #i #j #t.
    Protected(s,d,k,n,v,m) @i & (Erased(s,d,x,k) @t | ReadErased(s,d,x,k) @t) & K(m) @j ==>
    Ex y #h. #h < #j &
      ((Exposed(s,d,y) @h & (All z #r. Erased(s,d,z,k) @r ==> #h < #r)) |
       (ReadExposed(s,d,y) @h & (All z #r. ReadErased(s,d,z,k) @r ==> #h < #r)))"

// SP 800-38D §5.3 protects the hash subkey. Even with chosen inputs, learning
// it or the write key requires a prior reveal in this connection and direction
// before any erasure of this key at the revealing endpoint.
lemma hashSecrecy:
  all-traces "All s d k #i #j.
    Installed(s,d,k) @i & (K(multiplier(k)) @j | K(k) @j) ==>
    Ex y #h. #h < #j &
      ((Exposed(s,d,y) @h & (All z #r. Erased(s,d,z,k) @r ==> #h < #r)) |
       (ReadExposed(s,d,y) @h & (All z #r. ReadErased(s,d,z,k) @r ==> #h < #r)))"

// GCM authenticates the header and ciphertext (SP 800-38D §§5 and 7). A valid
// tag requires a prior send, an earlier nonce reuse under this key, or a prior
// reveal in this direction before erasure at the revealing endpoint.
lemma tagOrigin:
  all-traces "All s d k a c w #i #j.
    Installed(s,d,k) @i & K(fieldXor(mul(multiplier(k),fieldXor(
        fieldXor(mul(multiplier(k),mul(multiplier(k),toField(a))),
             mul(multiplier(k),toField(c))),lengths())),tagPad(k,w))) @j ==>
    (Ex r z #l. Sent(s,d,k,r,w,a,z,c,fieldXor(mul(multiplier(k),fieldXor(
        fieldXor(mul(multiplier(k),mul(multiplier(k),toField(a))),
             mul(multiplier(k),toField(c))),lengths())),tagPad(k,w))) @l & #l < #j) |
    (Ex q b #p. Repeated(q,b,k) @p & #p < #j) |
    (Ex y #h. #h < #j &
      ((Exposed(s,d,y) @h & (All z #r. Erased(s,d,z,k) @r ==> #h < #r)) |
       (ReadExposed(s,d,y) @h & (All z #r. ReadErased(s,d,z,k) @r ==> #h < #r))))"

// Acceptance requires a matching earlier send, an earlier nonce reuse under
// this key, or a timely reveal. The receiver has only its local state and the
// adversary's inputs. The reuse disjunct is necessary: after Repeat the
// adversary knows the batched tag at the receiver's nonce for a record no
// sender authenticated, as forbiddenAttack shows, and Receive has no extra
// check, so it would accept it. report.md explains why we witness this at the
// knowledge level rather than by a second Receive execution.
lemma origin:
  all-traces "All s d k n v a m c t #i. Accepted(s,d,k,n,v,a,m,c,t) @i ==>
    (Ex #j. Sent(s,d,k,n,v,a,m,c,t) @j & #j < #i) |
    (Ex q b #p. Repeated(q,b,k) @p & #p < #i) |
    (Ex y #h. #h < #i &
      ((Exposed(s,d,y) @h & (All z #r. Erased(s,d,z,k) @r ==> #h < #r)) |
       (ReadExposed(s,d,y) @h & (All z #r. ReadErased(s,d,z,k) @r ==> #h < #r))))"

// SP 800-38D §8 requires a fresh nonce for each record under one key. Two
// sends ordered in time that share a key and a nonce can only come from the
// sender that leaves its counter alone, so Repeat is the only source of reuse.
lemma sharedNonce:
  all-traces "All s d k n v a m c t q b r w z y u #i #j.
    Sent(s,d,k,n,v,a,m,c,t) @i & Sent(q,b,k,r,v,w,z,y,u) @j & #i < #j ==>
    Ex e f #p. Repeated(e,f,k) @p"

lemma once:
  all-traces "All s d k n v a m c t b q z u #i #j.
    Accepted(s,d,k,n,v,a,m,c,t) @i & Accepted(s,d,k,n,v,b,q,z,u) @j ==> #i = #j"

// RFC 9846 §5.3 and Appendix F.2 require ordered processing per key.
// The local sequence number advances even when a secret was revealed.
lemma recordOrder:
  all-traces "All s d k n v a m c t #i. Accepted(s,d,k,succ(n),v,a,m,c,t) @i ==>
    (Ex w b p z u #j. Accepted(s,d,k,n,w,b,p,z,u) @j & #j < #i)"

lemma executable:
  exists-trace "Ex s b x k u v w m p q y #a #i #j #r #h #o #l.
    Exposed(s,server(),b) @a &
    Wrote(s,client(),k,zero(),v,m) @i &
    Wrote(s,client(),k,succ(zero()),w,p) @j &
    Erased(s,client(),x,k) @r &
    Exposed(s,client(),update(x)) @h & K(update(x)) @o &
    Wrote(s,client(),u,zero(),y,q) @l &
    #a < #i & #i < #j & #j < #r & #r < #h & #h < #o & #o < #l & not (k = u)"

// Under one key the receiver accepts the chosen block before the private one.
// After delivery each endpoint reveals only the successor. The sender's
// reveal comes before the receiver erases its own copy.
lemma delivery:
  exists-trace "Ex s k v w a b m c t x c0 t0 #i #o #j #l #r #u #q #e #f.
    Chosen(s,client(),k,zero(),v,b) @i &
    Accepted(s,client(),k,zero(),v,a,b,c0,t0) @o &
    Protected(s,client(),k,succ(zero()),w,m) @j &
    Accepted(s,client(),k,succ(zero()),w,a,m,c,t) @l &
    Erased(s,client(),x,k) @r & Exposed(s,client(),update(x)) @u & K(update(x)) @q &
    #i < #o & #o < #j & #j < #l & #l < #r & #r < #u & #u < #q &
    ReadErased(s,client(),x,k) @e & ReadExposed(s,client(),update(x)) @f &
    #q < #e & #e < #f & not (x = update(x)) &
    (All y #p. Exposed(s,client(),y) @p ==> #p = #u) &
    (All y #p. ReadExposed(s,client(),y) @p ==> #p = #f)"

// The adversary supplies both blocks, waits until the sender erases the
// write key and learns the next secret before delivering the earlier tag.
// Only then does it reveal the receiver's still current old secret.
lemma publicBlocks:
  exists-trace "Ex s k v m t x #i #q #h #u #j #r #f #g.
    Tagged(s,client(),k,zero(),v,m) @i &
    Sent(s,client(),k,zero(),v,'header',m,'known',t) @i &
    Erased(s,client(),x,k) @q & Exposed(s,client(),update(x)) @h &
    K(update(x)) @u & K(t) @j & Accepted(s,client(),k,zero(),v,'header',m,'known',t) @r &
    ReadExposed(s,client(),x) @f & K(x) @g &
    #i < #q & #q < #h & #h < #u & #u < #j & #j < #r & #r < #f & #f < #g &
    (All y #p. Exposed(s,client(),y) @p ==> #p = #h) &
    (All y #p. ReadExposed(s,client(),y) @p ==> #p = #f)"

// The sender already transmits application data under the new key while
// the KeyUpdate is in flight. The receiver accepts the KeyUpdate first.
lemma updatedDelivery:
  exists-trace "Ex s x v w m c t b u #h #i #j #k #l #p.
    Chosen(s,client(),writeKey(x),zero(),v,'key_update') @h &
    Erased(s,client(),x,writeKey(x)) @i &
    Protected(s,client(),writeKey(update(x)),zero(),w,m) @j &
    Accepted(s,client(),writeKey(x),zero(),v,'header','key_update',c,t) @k &
    Advanced(s,client(),x,update(x)) @l &
    Accepted(s,client(),writeKey(update(x)),zero(),w,'header',m,b,u) @p &
    #h < #i & #i < #j & #j < #k & #k < #l & #l < #p &
    not (writeKey(x) = writeKey(update(x))) &
    not (Ex d y #q. Exposed(s,d,y) @q | ReadExposed(s,d,y) @q)"

// The forbidden attack of Joux, SP 800-38D Ref [5] and Appendix A, measured
// against HTTPS by Böck, Zauner, Devlin, Somorovsky and Jovanovic §3.1.
// Three records share one nonce. Each tag adds the same mask and the same
// header and length terms, so the XOR of the three tags keeps one copy of
// each and is the tag the receiver computes for the XOR of the three
// ciphertexts, which no sender authenticated. That step is the linearity of
// GHASH over GF(2^128) and is inside this theory. Factoring a tag difference
// to recover the hash subkey, which is how Joux recovers it, is not.
lemma forbiddenAttack:
  exists-trace "Ex s k v m1 m2 m3 t1 t2 t3 #i #j #l #q.
    Sent(s,client(),k,zero(),v,'header',m1,'one',t1) @i &
    Repeated(s,client(),k) @i &
    Sent(s,client(),k,zero(),v,'header',m2,'two',t2) @j &
    Repeated(s,client(),k) @j &
    Sent(s,client(),k,zero(),v,'header',m3,'three',t3) @l &
    Repeated(s,client(),k) @l &
    K(fieldXor(fieldXor(t1,t2),t3)) @q & #i < #j & #j < #l & #l < #q &
    fieldXor(fieldXor(t1,t2),t3) = fieldXor(mul(multiplier(k),fieldXor(fieldXor(
      mul(multiplier(k),mul(multiplier(k),toField('header'))),
      mul(multiplier(k),toField(fieldXor(fieldXor('one','two'),'three')))),lengths())),tagPad(k,v)) &
    not(fieldXor(fieldXor('one','two'),'three') = 'one') &
    not(fieldXor(fieldXor('one','two'),'three') = 'two') &
    not(fieldXor(fieldXor('one','two'),'three') = 'three') &
    not(Ex b y #p. Exposed(s,b,y) @p | ReadExposed(s,b,y) @p)"

end
#end_spthy

open Tamarin.Semantics
namespace Ghash

example : updatedDelivery = Holds FV PV deep updatedDelivery.deep := rfl
example : sentUpdate = Holds FV PV deep sentUpdate.deep := rfl
example : updateOrder = Holds FV PV deep updateOrder.deep := rfl

theorem rules : deep.rules = [Connect.deep, Send.deep, Choose.deep, Tag.deep, Receive.deep, Rotate.deep, Reveal.deep, Advance.deep, RevealRead.deep, Repeat.deep] := rfl
abbrev E := deep.sig.equations
abbrev M := MsgE FV PV E
abbrev Raw := Msg FV PV
abbrev History := StepSequence FV PV E
abbrev Reach (seq : History) (S : State FV PV E) := Reachable deep.sig deep.protocolAndDeductionRules seq S

noncomputable section

def client : M := MsgE.applySym "client" []
def server : M := MsgE.applySym "server" []
def start (s d : M) : M := MsgE.applySym "initial" [s,d]
def advance (x : M) : M := MsgE.applySym "update" [x]
def key (x : M) : M := MsgE.applySym "writeKey" [x]
def iv (x : M) : M := MsgE.applySym "writeIV" [x]
def first : M := MsgE.applySym "zero" []
def inc (n : M) : M := MsgE.applySym "succ" [n]
def encode (n : M) : M := MsgE.applySym "encode" [n]
def fieldXor (x y : M) : M := MsgE.applySym "fieldXor" [x,y]
def nonce (x n : M) := fieldXor (iv x) (encode n)
def payload (x n : M) := MsgE.applySym "privateBlock" [x,n]
def pad (k v : M) := MsgE.applySym "textPad" [k,v]
def cipher (x n : M) := fieldXor (payload x n) (pad (key x) (nonce x n))
def secret (s d : M) : Nat → M
  | 0 => start s d
  | e+1 => advance (secret s d e)
def counter : Nat → M
  | 0 => first
  | n+1 => inc (counter n)

/- A view marks generations of secrets, distinguishes counter encodings,
   or identifies the predecessor of a successor modulo the equations.
   A path follows projections through any number of nested pairs. -/
abbrev Path := List Bool
abbrev View := Path → Nat → Bool
inductive Focus where
  | secrets (s d : M)
  | counters
  | predecessor (n : M)
def Focus.isCounter : Focus → Bool | .counters => true | _ => false
abbrev Decorated := M × View

def shift (v : View) : View := fun p => fun
  | 0 => false
  | e+1 => v p e

def readOp (R : Focus) (f : String) (xs : List Decorated) : View := by
  classical
  exact match f,xs with
  | "pair", [x,y] => fun
    | [] => fun _ => false
    | false :: p => x.2 p
    | true :: p => y.2 p
  | "fst", [x] => fun p => x.2 (false :: p)
  | "snd", [x] => fun p => x.2 (true :: p)
  | "fieldXor", [x,y] => fun p e => x.2 p e ^^ y.2 p e
  | "initial", [s,d] => fun _ e => decide (R = .secrets s.1 d.1) && decide (e = 0)
  | "update", [x] => shift x.2
  | "writeKey", [x] => x.2
  | "multiplier", [k] => k.2
  | "client", [] => fun _ _ => R.isCounter
  | "zero", [] => fun _ e => R.isCounter && decide (e = 0)
  | "succ", [x] => match R with
    | .predecessor n => fun _ _ => decide (x.1 = n)
    | _ => shift x.2
  | "encode", [x] => fun p e => R.isCounter && x.2 p e
  | _, _ => fun _ _ => false

def algebra (R : Focus) : EquationModel FV PV Decorated where
  fresh n := (Msg.cls E (.fresh n), fun _ _ => false)
  pub n := (Msg.cls E (.pub n), fun _ _ => false)
  app f xs := (MsgE.applySym f (xs.map Prod.fst), readOp R f.text xs)

/- Each decorated message keeps its actual quotient class. -/
mutual
  theorem value (R : Focus) : ∀ m : Raw, ((algebra R).eval m).1 = Msg.cls E m
    | .fresh _ | .pub _ => rfl
    | .var v => nomatch v
    | .app f xs => by
        change MsgE.applySym f (((algebra R).evalList xs).map Prod.fst) = _
        rw [values, Msg.cls_app]
  theorem values (R : Focus) : ∀ xs : List Raw,
      ((algebra R).evalList xs).map Prod.fst = xs.map (Msg.cls E)
    | [] => rfl
    | x :: xs => by simp only [EquationModel.evalList, List.map_cons, value R x, values R xs]
end

/-- The view respects *every* equation, including pair projections, even
    when arguments are arbitrary terms containing private subexpressions. -/
theorem respects (R : Focus) : (algebra R).Respects E := by
  intro e he θ
  apply Prod.ext
  · rw [value, value]
    exact Msg.cls_eq_iff.mpr (EqE.inst he θ)
  change e ∈ [E[0], E[1], E[2], E[3], E[4], E[5], E[6], E[7], E[8]] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  funext p j
  let c (i : Nat) := ((algebra R).eval (θ i)).2 p j
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · exact Bool.xor_assoc (c 0) (c 1) (c 2)
  · exact Bool.xor_comm (c 0) (c 1)
  · exact Bool.xor_false (c 0)
  · exact Bool.xor_self (c 0)
  · rfl
  · rfl
  -- The reading of a block is invisible to this view, and so is its XOR.
  · rfl

def view (R : Focus) (m : M) : View := ((algebra R).onClass (respects R) m).2

theorem view_app (R : Focus) (f : FunctionSymbolName) (xs : List M) :
    view R (MsgE.applySym f xs) = readOp R f.text (xs.map fun m => (m, view R m)) := by
  obtain ⟨raw, rfl⟩ : ∃ raw : List Raw, xs = raw.map (Msg.cls E) := by
    induction xs with
    | nil => exact ⟨[], rfl⟩
    | cons x xs ih =>
      obtain ⟨t, rfl⟩ := Quotient.exists_rep x
      obtain ⟨ts, rfl⟩ := ih
      exact ⟨t :: ts, rfl⟩
  rw [← Msg.cls_app]
  change readOp R f.text ((algebra R).evalList raw) = _
  rw [EquationModel.evalList_eq_map, List.map_map]
  apply congrArg (readOp R f.text)
  apply List.map_congr_left
  intro t _
  exact Prod.ext (value R t) rfl


theorem viewSecret (s d t b : M) (e j : Nat) (p : Path) :
    view (.secrets s d) (secret t b e) p j = true ↔ s = t ∧ d = b ∧ e = j := by
  induction e generalizing j with
  | zero =>
    rw [secret,start,view_app]
    classical
    change (decide (Focus.secrets s d = .secrets t b) && decide (j = 0)) = true ↔ _
    simp [and_assoc,eq_comm (a := j)]
  | succ e ih =>
    rw [secret,advance,view_app]
    change shift (view (.secrets s d) (secret t b e)) p j = true ↔ _
    cases j <;> simp [shift,ih]

theorem viewKey (R : Focus) (x : M) : view R (key x) = view R x := by
  rw [key,view_app]
  rfl

def mult (k : M) := MsgE.applySym "multiplier" [k]
theorem viewH (R : Focus) (k : M) : view R (mult k) = view R k := by
  rw [mult,view_app]
  rfl

theorem viewFieldXor (R : Focus) (x y : M) :
    view R (fieldXor x y) = fun p j => view R x p j ^^ view R y p j := by
  rw [fieldXor,view_app]
  rfl

theorem viewCounter (n j : Nat) :
    view .counters (counter n) [] j = true ↔ n = j := by
  induction n generalizing j with
  | zero =>
    rw [counter,first,view_app]
    change (true && decide (j = 0)) = true ↔ _
    simp [eq_comm]
  | succ n ih =>
    rw [counter,inc,view_app]
    change shift (view .counters (counter n)) [] j = true ↔ _
    cases j <;> simp [shift,ih]

theorem viewNonce (x : M) (n j : Nat) :
    view .counters (nonce x (counter n)) [] j = true ↔ n = j := by
  rw [nonce,viewFieldXor,iv,encode,view_app,view_app]
  change (false ^^ (true && view .counters (counter n) [] j)) = true ↔ _
  simp [viewCounter]

theorem directions : client ≠ server := by
  intro h
  have he := congrArg (fun m => view .counters m [] 0) h
  simp only [client,server,view_app] at he
  exact Bool.noConfusion (show true = false from he)

theorem sameKey {s d t b : M} {e j : Nat}
    (h : key (secret s d e) = key (secret t b j)) : s = t ∧ d = b ∧ e = j := by
  have yes := (viewSecret s d s d e e []).mpr ⟨rfl,rfl,rfl⟩
  have he' := congrArg (fun m => view (.secrets s d) m [] e) h
  simp only [viewKey] at he'
  rw [he'] at yes
  obtain ⟨a,b,c⟩ := (viewSecret _ _ _ _ _ _ _).mp yes
  exact ⟨a,b,c.symm⟩

theorem sameCounter {x y : M} {n i : Nat}
    (h : nonce x (counter n) = nonce y (counter i)) : n = i := by
  have v := (viewNonce x n n).mpr rfl
  rw [h] at v
  exact ((viewNonce _ _ _).mp v).symm

theorem predecessor {n m : M} (h : inc n = inc m) : n = m := by
  classical
  have cmp := congrArg (fun y => view (.predecessor m) y [] 0) h
  simp only [inc,view_app] at cmp
  change decide (n = m) = decide (m = m) at cmp
  simpa using cmp

theorem notFirst (n : M) : inc n ≠ first := by
  intro h
  have cmp := congrArg (fun y => view .counters y [] 0) h
  simp only [inc,first,view_app] at cmp
  exact Bool.noConfusion (show false = true from cmp)

/-- A message is safe if no path shows a secret at or below generation e
    in the selected direction. Public updates shift all marks upwards. -/
def Clear (e : Nat) (u : View) := ∀ p j, j ≤ e → u p j = false
def Safe (s d : M) (e : Nat) (m : M) := Clear e (view (.secrets s d) m)

theorem shiftClear (e : Nat) {v : View} (h : Clear e v) : Clear e (shift v) := by
  intro p j hj
  cases j with
  | zero => rfl
  | succ j => exact h p j (by omega)

theorem publicOp (s d : M) (e : Nat) (f : String) (xs : List Decorated)
    (hk : f ≠ "initial") (safe : ∀ a ∈ xs, Clear e a.2) :
    Clear e (readOp (.secrets s d) f xs) := by
  unfold readOp
  split
  · rename_i x y
    intro p j hj
    cases p with
    | nil => rfl
    | cons b p =>
      cases b
      · exact safe x (by simp) p j hj
      · exact safe y (by simp) p j hj
  · rename_i x
    exact fun p => safe x (by simp) (false :: p)
  · rename_i x
    exact fun p => safe x (by simp) (true :: p)
  · rename_i x y
    intro p j hj
    simp only [safe x (by simp) p j hj,safe y (by simp) p j hj,Bool.xor_false]
  · exact (hk rfl).elim
  · rename_i x
    exact shiftClear e (safe x (by simp))
  · rename_i x
    exact safe x (by simp)
  · rename_i k
    exact safe k (by simp)
  · exact fun _ _ _ => rfl
  · exact fun _ _ _ => rfl
  · rename_i x
    exact shiftClear e (safe x (by simp))
  · exact fun _ _ _ => rfl
  · exact fun _ _ _ => rfl

theorem closed (s d : M) (e : Nat) : DeductionClosed deep.sig (Safe s d e) where
  pub _ _ _ _ := rfl
  nat h := by cases h
  app f hf pub _ args _ h := by
    have allowed : deep.sig.funs.all (fun a =>
        a.priv || (a.name.text != "initial")) = true := by decide
    have good := List.all_eq_true.mp allowed f hf
    simp [pub] at good
    rw [Msg.cls_app]
    unfold Safe
    rw [view_app]
    apply publicOp _ _ _ _ _ good
    intro a ha
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
    exact h t ht
  dest _ _ _ _ _ h := by cases h
  elem _ h := by rcases h with ⟨h,_⟩ | ⟨_,h,_⟩ <;> cases h


/- A disclosure matters only if its generation is at most the generation
   in question. The trace argument below relates this to the erasure time. -/
def exposed (s d x : M) : GFact FV PV E := ⟨"Exposed",false,[s,d,x]⟩
def readExposed (s d x : M) : GFact FV PV E := ⟨"ReadExposed",false,[s,d,x]⟩

def Leaked (seq : History) (s d : M) (e : Nat) : Prop :=
  ∃ (i : Nat) (g : GroundRuleInstance FV PV E) (S : State FV PV E) (t b x : M),
    seq[i]? = some (g,S) ∧ (exposed t b x ∈ g.actions ∨ readExposed t b x ∈ g.actions) ∧ ¬ Safe s d e x

theorem leakLater {seq : History} {a} {s d : M} {e : Nat}
    (h : Leaked seq s d e) : Leaked (seq ++ [a]) s d e := by
  obtain ⟨i,g,U,t,b,x,hi,act,mark⟩ := h
  have lt := (List.getElem?_eq_some_iff.mp hi).1
  exact ⟨i,g,U,t,b,x,by rw [List.getElem?_append_left lt,hi],act,mark⟩

def Guard (seq : History) (m : M) := ∀ s d e, ¬ Leaked seq s d e → Safe s d e m

theorem guardClosed (seq : History) : DeductionClosed deep.sig (Guard seq) where
  pub p s d e _ := (closed s d e).pub p
  nat h := by cases h
  app f hf pub det args len h s d e live :=
    (closed s d e).app f hf pub det args len (fun a ha => h a ha s d e live)
  dest _ _ _ _ _ h := by cases h
  elem _ h := by rcases h with ⟨h,_⟩ | ⟨_,h,_⟩ <;> cases h

theorem safeCipher (s d x n : M) (e : Nat) : Safe s d e (cipher x n) := by
  unfold Safe Clear
  rw [cipher,viewFieldXor,payload,pad,view_app,view_app]
  exact fun _ _ _ => rfl

theorem safeTag (s d x y z v : M) (e : Nat) :
    Safe s d e (fieldXor (MsgE.applySym "mul" [x,y]) (MsgE.applySym "tagPad" [z,v])) := by
  unfold Safe Clear
  rw [viewFieldXor,view_app,view_app]
  exact fun _ _ _ => rfl

theorem safeOut {seq : History} {S S' : State FV PV E} {g : GroundRuleInstance FV PV E}
    (ih : ∀ m, Known S m → Guard seq m)
    (hs : Steps deep.sig deep.protocolAndDeductionRules S g S')
    (hg : IsGroundInstance deep.sig deep.rules g)
    (m : M) (hm : ⟨"Out",false,[m]⟩ ∈ g.conclusions) :
    Guard (seq ++ [(g,S')]) m := by
    intro s d e live
    simp only [rules, isGroundInstance_cons, isGroundInstance_nil, or_false] at hg
    rcases hg with ⟨θ, sorted, rfl⟩ | ⟨θ, -, rfl⟩ | ⟨θ, -, rfl⟩ | ⟨θ, -, rfl⟩ | ⟨θ, -, rfl⟩ | ⟨θ, -, rfl⟩ | ⟨θ, -, rfl⟩ | ⟨_,-,rfl⟩ | ⟨θ,-,rfl⟩ | ⟨θ,-,rfl⟩
    all_goals try solve | simp [Rule.inst,Fact.inst,Advance.deep,RevealRead.deep,Repeat.deep] at hm
    · simp [Rule.inst,Fact.inst,Connect.deep,Term.inst_var] at hm
      obtain ⟨k,hk⟩ := sorted ⟨"cid",.fresh⟩
      rw [hm,hk]
      exact fun _ _ _ => rfl
    · let x := Msg.cls E (θ ⟨"x",.msg⟩)
      let n := Msg.cls E (θ ⟨"n",.msg⟩)
      simp [Rule.inst,Fact.inst,Send.deep,Term.inst_var,Term.inst_app,Msg.cls_app] at hm
      rcases hm with rfl | rfl | rfl
      · unfold Safe
        rw [view_app]
        exact fun _ _ _ => rfl
      · exact safeCipher s d x n e
      · apply safeTag
    · let plain := Msg.cls E (θ ⟨"m",.msg⟩)
      simp [Rule.inst,Fact.inst,Choose.deep,Term.inst_var,Term.inst_app,Msg.cls_app] at hm
      rcases hm with rfl | rfl | rfl
      · unfold Safe
        rw [view_app]
        exact fun _ _ _ => rfl
      · have clean : Safe s d e plain := ih plain (.inr (.inr
          (hs.premise_mem (by simp [Rule.inst,Fact.inst,Choose.deep,Term.inst_var,plain])))) s d e
          (fun h => live (leakLater h))
        unfold Safe Clear
        rw [view_app]
        intro path j lt
        exact (Bool.xor_false _).trans (clean path j lt)
      · apply safeTag
    · simp [Rule.inst,Fact.inst,Tag.deep,Term.inst_var,Term.inst_app,Msg.cls_app] at hm
      rcases hm with rfl | rfl
      · unfold Safe
        rw [view_app]
        exact fun _ _ _ => rfl
      · apply safeTag
    · simp [Rule.inst,Fact.inst,Receive.deep] at hm
    · simp [Rule.inst,Fact.inst,Rotate.deep] at hm
    · simp [Rule.inst,Fact.inst,Reveal.deep,Term.inst_var] at hm
      subst m
      apply Classical.byContradiction
      intro mark
      apply live
      exact ⟨seq.length, Reveal.deep.inst E θ,S',Msg.cls E (θ ⟨"s",.msg⟩),
        Msg.cls E (θ ⟨"d",.msg⟩),Msg.cls E (θ ⟨"x",.msg⟩),
        by simp [E],.inl (List.Mem.head _),mark⟩
    · simp [Rule.inst,Fact.inst,RevealRead.deep,Term.inst_var] at hm
      subst m
      apply Classical.byContradiction
      intro mark
      apply live
      exact ⟨seq.length, RevealRead.deep.inst E θ,S',Msg.cls E (θ ⟨"s",.msg⟩),
        Msg.cls E (θ ⟨"d",.msg⟩),Msg.cls E (θ ⟨"x",.msg⟩),
        by simp [E],.inr (List.Mem.head _),mark⟩
    -- The reused nonce releases the counter and a tag, never the keystream.
    · simp [Rule.inst,Fact.inst,Repeat.deep,Term.inst_var,Term.inst_app,Msg.cls_app] at hm
      rcases hm with rfl | rfl
      · unfold Safe
        rw [view_app]
        exact fun _ _ _ => rfl
      · apply safeTag

theorem network {seq : History} {S} (hr : Reach seq S) :
    ∀ m, Known S m → Guard seq m := by
  refine hr.knowledge_invariant (P := Guard) (by decide)
    (fun _ _ _ h s d e live => h s d e (fun l => live (leakLater l))) guardClosed ?fresh ?protocol
  case fresh =>
    intro seq S S' k _ _ s d e _ p j _
    rfl
  case protocol =>
    intro seq S g S' _ ih hs hg m hm s d e live
    exact safeOut ih hs hg m hm s d e live

#print axioms respects
#print axioms network


/- At any prefix each direction has at most one linear Write fact.
   The pair (epoch, counter) bounds all past writes in lexicographic
   order. Every erased generation is strictly below the current one. -/
abbrev G := GroundRuleInstance FV PV E
abbrev F := GFact FV PV E
abbrev St := State FV PV E
abbrev Fire (S : St) (g : G) (U : St) := Steps deep.sig deep.protocolAndDeductionRules S g U

def slot (s d x n : M) : F := ⟨"Write",false,[s,d,x,n]⟩
def wrote (s d k n v m : M) : F := ⟨"Wrote",false,[s,d,k,n,v,m]⟩
def erased (s d x k : M) : F := ⟨"Erased",false,[s,d,x,k]⟩
def reader (s d x n : M) : F := ⟨"Read",false,[s,d,x,n]⟩
def accepted (s d k n v a m c t : M) : F := ⟨"Accepted",false,[s,d,k,n,v,a,m,c,t]⟩
def readErased (s d x k : M) : F := ⟨"ReadErased",false,[s,d,x,k]⟩
def repeated (s d k : M) : F := ⟨"Repeated",false,[s,d,k]⟩

/-- No step of this prefix reuses a nonce under the write key of `o`.
    The table of issued records is a function of the nonce only here. -/
def Quiet (seq : History) (o : M) : Prop :=
  ∀ (i : Nat) (g : G) (U : St), seq[i]? = some (g,U) →
    ∀ t b, repeated t b (key o) ∉ g.actions

theorem Quiet.prefix {seq : History} {o : M} {a} (h : Quiet (seq ++ [a]) o) : Quiet seq o := by
  intro i g U hi t b mem
  have lt := (List.getElem?_eq_some_iff.mp hi).1
  exact h i g U (by rw [List.getElem?_append_left lt, hi]) t b mem

theorem Quiet.witness {seq : History} {o : M} (h : ¬ Quiet seq o) :
    ∃ (i : Nat) (g : G) (U : St) (t b : M),
      seq[i]? = some (g,U) ∧ repeated t b (key o) ∈ g.actions :=
  Classical.byContradiction fun miss =>
    h (fun i g U hi t b mem => miss ⟨i,g,U,t,b,hi,mem⟩)

def Bounds (s d : M) (g : G) (e n : Nat) : Prop :=
  (∀ k j v m, wrote s d k j v m ∈ g.actions →
    ∃ a b, k = key (secret s d a) ∧ v = nonce (secret s d a) (counter b) ∧
      (a < e ∨ a = e ∧ b < n)) ∧
  (∀ x k, erased s d x k ∈ g.actions → ∃ a, x = secret s d a ∧ a < e)

def Past (s d : M) (seq : History) (e n : Nat) : Prop :=
  ∀ p ∈ seq, Bounds s d p.1 e n

def HoldsSlot (s d : M) (seq : History) (S : St) (e n : Nat) : Prop :=
  ∀ x j, 0 < S (slot s d x j) →
    S (slot s d x j) = 1 ∧ x = secret s d e ∧ j = counter n ∧ 0 < consumed seq (frFact s)

def Cursor (s d : M) (seq : History) (S : St) :=
  ∃ e n, Past s d seq e n ∧ HoldsSlot s d seq S e n ∧
    (0 < consumed seq (frFact s) ∨ e = 0 ∧ n = 0)

variable {s d x n : M} {seq : History} {S U : St} {g : G}

theorem Past.next {e j e' j' : Nat} (old : Past s d seq e j)
    (mono : e < e' ∨ e = e' ∧ j ≤ j') (now : Bounds s d g e' j') :
    Past s d (seq ++ [(g,U)]) e' j' := by
  intro p hp
  rcases List.mem_append.mp hp with prev | recent
  · obtain ⟨w,r⟩ := old p prev
    constructor
    · intro k i v m ha
      obtain ⟨a,b,hk,hv,hlt⟩ := w _ _ _ _ ha
      exact ⟨a,b,hk,hv,by omega⟩
    · intro t k ha
      obtain ⟨a,ht,hlt⟩ := r _ _ ha
      exact ⟨a,ht,by omega⟩
  · obtain rfl := List.mem_singleton.mp recent
    exact now

theorem writeStep (hs : Fire S g U) {k j v m : M} (ha : wrote s d k j v m ∈ g.actions) :
    ∃ a, slot s d a j ∈ g.premises ∧ slot s d a (inc j) ∈ g.conclusions ∧
      k = key a ∧ v = nonce a j := by
  have hg := Theory.isGroundInstance_of_action hs ha (by simp [wrote])
  simp only [rules,isGroundInstance_cons,isGroundInstance_nil,or_false] at hg
  rcases hg with ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨_,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩
  all_goals try solve | simp [Rule.inst,Fact.inst,Advance.deep,RevealRead.deep,Repeat.deep,wrote] at ha
  · simp [Rule.inst,Fact.inst,Connect.deep,wrote] at ha
  · simp [Rule.inst,Fact.inst,Send.deep,Term.inst_app,Term.inst_var,Msg.cls_app,wrote] at ha
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := ha
    simp only [Rule.inst,Fact.inst,Send.deep,Term.inst_app,Term.inst_var,Msg.cls_app,List.map]
    exact ⟨_,List.Mem.head _,List.Mem.head _,rfl,rfl⟩
  · simp [Rule.inst,Fact.inst,Choose.deep,Term.inst_app,Term.inst_var,Msg.cls_app,wrote] at ha
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := ha
    simp only [Rule.inst,Fact.inst,Choose.deep,Term.inst_app,Term.inst_var,Msg.cls_app,List.map]
    exact ⟨_,List.Mem.head _,List.Mem.head _,rfl,rfl⟩
  · simp [Rule.inst,Fact.inst,Tag.deep,Term.inst_app,Term.inst_var,Msg.cls_app,wrote] at ha
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := ha
    simp only [Rule.inst,Fact.inst,Tag.deep,Term.inst_app,Term.inst_var,Msg.cls_app,List.map]
    exact ⟨_,List.Mem.head _,List.Mem.head _,rfl,rfl⟩
  · simp [Rule.inst,Fact.inst,Receive.deep,wrote] at ha
  · simp [Rule.inst,Fact.inst,Rotate.deep,wrote] at ha
  · simp [Rule.inst,Fact.inst,Reveal.deep,wrote] at ha

theorem eraseStep (hs : Fire S g U) {k : M} (ha : erased s d x k ∈ g.actions) :
    ∃ j, slot s d x j ∈ g.premises ∧ slot s d (advance x) first ∈ g.conclusions ∧ k = key x := by
  have hg := Theory.isGroundInstance_of_action hs ha (by simp [erased])
  simp only [rules,isGroundInstance_cons,isGroundInstance_nil,or_false] at hg
  rcases hg with ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨_,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩
  all_goals try solve | simp [Rule.inst,Fact.inst,Advance.deep,RevealRead.deep,Repeat.deep,erased] at ha
  · simp [Rule.inst,Fact.inst,Connect.deep,erased] at ha
  · simp [Rule.inst,Fact.inst,Send.deep,erased] at ha
  · simp [Rule.inst,Fact.inst,Choose.deep,erased] at ha
  · simp [Rule.inst,Fact.inst,Tag.deep,erased] at ha
  · simp [Rule.inst,Fact.inst,Receive.deep,erased] at ha
  · simp [Rule.inst,Fact.inst,Rotate.deep,Term.inst_app,Term.inst_var,Msg.cls_app,erased] at ha
    obtain ⟨rfl,rfl,rfl,rfl⟩ := ha
    simp only [Rule.inst,Fact.inst,Rotate.deep,Term.inst_app,Term.inst_var,Msg.cls_app,List.map]
    exact ⟨_,List.Mem.head _,List.Mem.head _,rfl⟩
  · simp [Rule.inst,Fact.inst,Reveal.deep,erased] at ha

def Cleared (s d : M) (S : St) (g : G) : Prop :=
  ∀ a b, S (slot s d a b) ≤ lfacts g.premises (slot s d a b)

theorem spent {e i : Nat} (hs : Fire S g U) (held : HoldsSlot s d seq S e i)
    (prem : slot s d x n ∈ g.premises) :
    x = secret s d e ∧ n = counter i ∧ 0 < consumed seq (frFact s) ∧ Cleared s d S g := by
  obtain ⟨one,rfl,rfl,active⟩ := held x n (hs.premise_mem prem)
  refine ⟨rfl,rfl,active,?_⟩
  intro a b
  by_cases ha : 0 < S (slot s d a b)
  · obtain ⟨_,rfl,rfl,_⟩ := held a b ha
    rw [one]
    exact lfacts_pos.mpr ⟨prem,rfl⟩
  · omega

def Writes (s d x n : M) (g : G) : Prop :=
  ∀ a b, slot s d a b ∈ g.conclusions →
    Multiset.ofList g.conclusions (slot s d a b) = 1 ∧ a = x ∧ b = n

theorem reissue {e i : Nat} (hs : Fire S g U) (clear : Cleared s d S g)
    (activated : 0 < consumed (seq ++ [(g,U)]) (frFact s))
    (written : Writes s d (secret s d e) (counter i) g)
    (past : Past s d (seq ++ [(g,U)]) e i) :
    Cursor s d (seq ++ [(g,U)]) U := by
  refine ⟨e,i,past,?_,Or.inl activated⟩
  intro a b pos
  have eq : U (slot s d a b) = Multiset.ofList g.conclusions (slot s d a b) := by
    rw [hs.2.1]
    simp only [Multiset.union,Multiset.diff,Nat.sub_eq_zero_of_le (clear a b),Nat.zero_add]
  rw [eq] at pos ⊢
  obtain ⟨one,aa,bb⟩ := written a b (Multiset.ofList_pos.mp pos)
  exact ⟨one,aa,bb,activated⟩

theorem noOutput (hs : Fire S g U) (old : Cursor s d seq S)
    (absent : ¬ ∃ x n, slot s d x n ∈ g.conclusions) :
    Cursor s d (seq ++ [(g,U)]) U := by
  obtain ⟨e,i,past,held,live⟩ := old
  have now : Bounds s d g e i := by
    constructor
    · intro k j v m ha
      obtain ⟨a,_,out,_⟩ := writeStep hs ha
      exact (absent ⟨_,_,out⟩).elim
    · intro a k ha
      obtain ⟨j,_,out,_⟩ := eraseStep hs ha
      exact (absent ⟨_,_,out⟩).elim
  refine ⟨e,i,past.next (.inr ⟨rfl,Nat.le_refl _⟩) now,?_,?_⟩
  · intro a b pos
    have le : U (slot s d a b) ≤ S (slot s d a b) := by
      have h : slot s d a b ∉ g.conclusions := fun l => absent ⟨a,b,l⟩
      rw [hs.2.1]
      simp only [Multiset.union,Multiset.diff,Multiset.ofList_eq_zero h]
      omega
    obtain ⟨one,aa,bb,live⟩ := held a b (Nat.lt_of_lt_of_le pos le)
    exact ⟨by omega,aa,bb,by rw [consumed_append]; omega⟩
  · rw [consumed_append]
    omega

theorem openState {e i : Nat} (hr : Reach (seq ++ [(g,U)]) U)
    (hs : Fire S g U) (past : Past s d seq e i) (held : HoldsSlot s d seq S e i)
    (live : 0 < consumed seq (frFact s) ∨ e = 0 ∧ i = 0) (fr : frFact s ∈ g.premises)
    (out : Writes s d (start s d) first g) (now : Bounds s d g 0 0) :
    Cursor s d (seq ++ [(g,U)]) U := by
  have h := Nat.le_trans (hr.consumed_le_produced (frFact s))
    (hr.produced_fresh_le_one (Theory.noFreshConclusion (by decide)) _)
  have f : 0 < lfacts g.premises (frFact s) := lfacts_pos.mpr ⟨fr,rfl⟩
  rw [consumed_append,consumed_singleton] at h
  have he : e = 0 := by omega
  have hi : i = 0 := by omega
  subst e i
  apply reissue (seq := seq) (e := 0) (i := 0) hs _ _ out (past.next (.inr ⟨rfl,Nat.le_refl _⟩) now)
  · intro a b
    by_cases hpos : 0 < S (slot s d a b)
    · have hcons := (held a b hpos).2.2.2
      omega
    · omega
  · rw [consumed_append,consumed_singleton]
    omega


theorem cursors (s d : M) (hr : Reach seq S) : Cursor s d seq S := by
  induction hr with
  | empty => exact ⟨0,0,by simp [Past],by simp [HoldsSlot,Multiset.empty],.inr ⟨rfl,rfl⟩⟩
  | @step seq S g U hr hs hf old =>
    by_cases has : ∃ x n, slot s d x n ∈ g.conclusions
    case neg => exact noOutput hs old has
    obtain ⟨x,n,out⟩ := has
    obtain ⟨e,i,past,held,live⟩ := old
    have hg := Theory.isGroundInstance_of_conclusion hs out
      (by simp [slot]) (by simp [slot]) (by simp [slot])
    simp only [rules,isGroundInstance_cons,isGroundInstance_nil,or_false] at hg
    rcases hg with ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨_,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩
    all_goals try solve | simp [Rule.inst,Fact.inst,Advance.deep,RevealRead.deep,Repeat.deep,slot] at out
    · simp [Rule.inst,Fact.inst,Connect.deep,Term.inst_app,Term.inst_var,Msg.cls_app,slot] at out
      rcases out with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
      · apply openState (hr.step hs hf) hs past held live (List.Mem.head _)
        · simp [Writes,Rule.inst,Fact.inst,Connect.deep,Term.inst_app,Term.inst_var,
            Msg.cls_app,Multiset.ofList_apply,List.count_cons,slot,start,first,
            show MsgE.applySym (E := E) "client" ([] : List M) ≠ MsgE.applySym "server" [] from directions,
            show MsgE.applySym (E := E) "server" ([] : List M) ≠ MsgE.applySym "client" [] from Ne.symm directions]
        · simp [Bounds,wrote,erased,Rule.inst,Fact.inst,Connect.deep]
      · apply openState (hr.step hs hf) hs past held live (List.Mem.head _)
        · simp [Writes,Rule.inst,Fact.inst,Connect.deep,Term.inst_app,Term.inst_var,
            Msg.cls_app,Multiset.ofList_apply,List.count_cons,slot,start,first,
            show MsgE.applySym (E := E) "client" ([] : List M) ≠ MsgE.applySym "server" [] from directions,
            show MsgE.applySym (E := E) "server" ([] : List M) ≠ MsgE.applySym "client" [] from Ne.symm directions]
        · simp [Bounds,wrote,erased,Rule.inst,Fact.inst,Connect.deep]
    · simp [Rule.inst,Fact.inst,Send.deep,Term.inst_app,Term.inst_var,Msg.cls_app,slot] at out
      obtain ⟨rfl,rfl,rfl,rfl⟩ := out
      obtain ⟨hx,hn,act,clear⟩ := spent (x := Msg.cls E (σ ⟨"x",.msg⟩))
        (n := Msg.cls E (σ ⟨"n",.msg⟩)) hs held (List.Mem.head _)
      refine reissue (e := e) (i := i+1) hs clear
        (by rw [consumed_append]; omega) ?_ (past.next (.inr ⟨rfl,by omega⟩) ?_)
      · simp [Writes,Rule.inst,Fact.inst,Send.deep,Term.inst_app,Term.inst_var,Msg.cls_app,
          Multiset.ofList_apply,List.count_cons,slot,counter,inc,hx,hn]
      · constructor
        · intro k j v m ha
          obtain ⟨a,prem,_,hk,hv⟩ := writeStep hs ha
          obtain ⟨_,ha',hj,_⟩ := held a j (hs.premise_mem prem)
          exact ⟨e,i,hk.trans (congrArg key ha'),by rw [hv,ha',hj],.inr ⟨rfl,by omega⟩⟩
        · simp [Rule.inst,Fact.inst,Send.deep,erased]
    · simp [Rule.inst,Fact.inst,Choose.deep,Term.inst_app,Term.inst_var,Msg.cls_app,slot] at out
      obtain ⟨rfl,rfl,rfl,rfl⟩ := out
      obtain ⟨hx,hn,act,clear⟩ := spent (x := Msg.cls E (σ ⟨"x",.msg⟩))
        (n := Msg.cls E (σ ⟨"n",.msg⟩)) hs held (List.Mem.head _)
      refine reissue (e := e) (i := i+1) hs clear
        (by rw [consumed_append]; omega) ?_ (past.next (.inr ⟨rfl,by omega⟩) ?_)
      · simp [Writes,Rule.inst,Fact.inst,Choose.deep,Term.inst_app,Term.inst_var,Msg.cls_app,
          Multiset.ofList_apply,List.count_cons,slot,counter,inc,hx,hn]
      · constructor
        · intro k j v m ha
          obtain ⟨a,prem,_,hk,hv⟩ := writeStep hs ha
          obtain ⟨_,ha',hj,_⟩ := held a j (hs.premise_mem prem)
          exact ⟨e,i,hk.trans (congrArg key ha'),by rw [hv,ha',hj],.inr ⟨rfl,by omega⟩⟩
        · simp [Rule.inst,Fact.inst,Choose.deep,erased]
    · simp [Rule.inst,Fact.inst,Tag.deep,Term.inst_app,Term.inst_var,Msg.cls_app,slot] at out
      obtain ⟨rfl,rfl,rfl,rfl⟩ := out
      obtain ⟨hx,hn,act,clear⟩ := spent (x := Msg.cls E (σ ⟨"x",.msg⟩))
        (n := Msg.cls E (σ ⟨"n",.msg⟩)) hs held (List.Mem.head _)
      refine reissue (e := e) (i := i+1) hs clear
        (by rw [consumed_append]; omega) ?_ (past.next (.inr ⟨rfl,by omega⟩) ?_)
      · simp [Writes,Rule.inst,Fact.inst,Tag.deep,Term.inst_app,Term.inst_var,Msg.cls_app,
          Multiset.ofList_apply,List.count_cons,slot,counter,inc,hx,hn]
      · constructor
        · intro k j v m ha
          obtain ⟨a,prem,_,hk,hv⟩ := writeStep hs ha
          obtain ⟨_,ha',hj,_⟩ := held a j (hs.premise_mem prem)
          exact ⟨e,i,hk.trans (congrArg key ha'),by rw [hv,ha',hj],.inr ⟨rfl,by omega⟩⟩
        · simp [Rule.inst,Fact.inst,Tag.deep,erased]
    · simp [Rule.inst,Fact.inst,Receive.deep,slot] at out
    · simp [Rule.inst,Fact.inst,Rotate.deep,Term.inst_app,Term.inst_var,Msg.cls_app,slot] at out
      obtain ⟨rfl,rfl,rfl,rfl⟩ := out
      obtain ⟨hx,hn,act,clear⟩ := spent (x := Msg.cls E (σ ⟨"x",.msg⟩))
        (n := Msg.cls E (σ ⟨"n",.msg⟩)) hs held (List.Mem.head _)
      refine reissue (e := e+1) (i := 0) hs clear
        (by rw [consumed_append]; omega) ?_ (past.next (.inl (by omega)) ?_)
      · simp [Writes,Rule.inst,Fact.inst,Rotate.deep,Term.inst_app,Term.inst_var,Msg.cls_app,
          Multiset.ofList_apply,List.count_cons,slot,counter,first,secret,advance,hx]
      · constructor
        · simp [Rule.inst,Fact.inst,Rotate.deep,wrote]
        · intro a k ha
          obtain ⟨j,prem,_⟩ := eraseStep hs ha
          exact ⟨e,(held a j (hs.premise_mem prem)).2.1,by omega⟩
    · simp [Rule.inst,Fact.inst,Reveal.deep,Term.inst_var,slot] at out
      obtain ⟨rfl,rfl,rfl,rfl⟩ := out
      obtain ⟨hx,hn,act,clear⟩ := spent (x := Msg.cls E (σ ⟨"x",.msg⟩))
        (n := Msg.cls E (σ ⟨"n",.msg⟩)) hs held (List.Mem.head _)
      refine reissue (e := e) (i := i) hs clear
        (by rw [consumed_append]; omega) ?_ (past.next (.inr ⟨rfl,by omega⟩) ?_)
      · simp [Writes,Rule.inst,Fact.inst,Reveal.deep,Term.inst_var,
          Multiset.ofList_apply,List.count_cons,slot,hx,hn]
      · simp [Bounds,wrote,erased,Rule.inst,Fact.inst,Reveal.deep]
    -- Repeat returns the sending state unchanged, so the counter stands still.
    · simp [Rule.inst,Fact.inst,Repeat.deep,Term.inst_app,Term.inst_var,Msg.cls_app,slot] at out
      obtain ⟨rfl,rfl,rfl,rfl⟩ := out
      obtain ⟨hx,hn,act,clear⟩ := spent (x := Msg.cls E (σ ⟨"x",.msg⟩))
        (n := Msg.cls E (σ ⟨"n",.msg⟩)) hs held (List.Mem.head _)
      refine reissue (e := e) (i := i) hs clear
        (by rw [consumed_append]; omega) ?_ (past.next (.inr ⟨rfl,by omega⟩) ?_)
      · simp [Writes,Rule.inst,Fact.inst,Repeat.deep,Term.inst_app,Term.inst_var,Msg.cls_app,
          Multiset.ofList_apply,List.count_cons,slot,hx,hn]
      · simp [Bounds,wrote,erased,Rule.inst,Fact.inst,Repeat.deep]

#print axioms cursors


/-- A send uses the current key. An earlier send with the same key and
    nonce would need a strictly smaller counter with the same encoding. -/
theorem noPrevious {i j : Nat} {h : G} {V : St} {t b k a v m z : M}
    (hr : Reach seq S) (hi : seq[i]? = some (g,U)) (hj : seq[j]? = some (h,V))
    (wi : wrote s d k n v m ∈ g.actions) (wj : wrote t b k a v z ∈ h.actions)
    (lt : i < j) : False := by
  obtain ⟨prior,stepNow,_⟩ := hr.step_at hj
  obtain ⟨y,prem,_,hk,hv⟩ := writeStep stepNow wj
  obtain ⟨e,l,bounds,held,_⟩ := cursors t b prior
  obtain ⟨_,hy,ha,_⟩ := held y a (stepNow.premise_mem prem)
  obtain ⟨earlier,stepThen,_⟩ := hr.step_at hi
  obtain ⟨x,px,_,hk',_⟩ := writeStep stepThen wi
  obtain ⟨f,u,_,held',_⟩ := cursors s d earlier
  obtain ⟨_,hx,_,_⟩ := held' x n (stepThen.premise_mem px)
  rw [hy] at hk hv
  rw [ha] at hv
  rw [hx] at hk'
  obtain ⟨rfl,rfl,rfl⟩ := sameKey (hk'.symm.trans hk)
  have prev : (g,U) ∈ seq.take j := List.mem_of_getElem? (i := i) (by simp [lt,hi])
  obtain ⟨p,q,hp,hq,lq⟩ := (bounds _ prev).1 _ _ _ _ wi
  have ep := (sameKey (hp.symm.trans hk)).2.2
  have qj := sameCounter (hq.symm.trans hv)
  omega

theorem nonceUnique : uniqueNonce := by
  rw [uniqueNonce,holds_allTraces_iff _ _ _ _ rfl]
  intro seq S hr _ θ _
  simp only [uniqueNonce.deep]
  tamarin_sat
  rintro s _ d _ k _ n _ v _ m _ q _ b _ r _ z _ qi qj
    ⟨⟨i,g,U,rfl,hi,wi⟩,⟨j,h,V,rfl,hj,wj⟩⟩
  rw [stepTime_inj]
  exact Nat.le_antisymm (Nat.le_of_not_lt (noPrevious hr hj hi wj wi))
    (Nat.le_of_not_lt (noPrevious hr hi hj wi wj))

#print axioms nonceUnique


-- The receive counter is independent of the send counter. Its current
-- generation and position strictly bound every earlier acceptance.
def ReadState (s d : M) (seq : History) (S : St) :=
  ∃ e n : Nat,
    (∀ p ∈ seq, ∀ x k, readErased s d x k ∈ p.1.actions →
      ∃ a, x = secret s d a ∧ k = key x ∧ a < e) ∧
    (∀ p ∈ seq, ∀ k j v a m c t, accepted s d k j v a m c t ∈ p.1.actions →
      ∃ f b, k = key (secret s d f) ∧ j = counter b ∧ (f < e ∨ f = e ∧ b < n)) ∧
    (∀ x j, 0 < S (reader s d x j) →
      S (reader s d x j) = 1 ∧ x = secret s d e ∧ j = counter n ∧ 0 < consumed seq (frFact s)) ∧
    (0 < consumed seq (frFact s) ∨ e = 0 ∧ n = 0)

theorem readsWith (hs : Fire S g U) {k v a m c t : M}
    (action : accepted s d k n v a m c t ∈ g.actions) :
    ∃ x, k = key x ∧ reader s d x n ∈ g.premises ∧
      reader s d x (inc n) ∈ g.conclusions ∧ v = nonce x n := by
  have source := Theory.isGroundInstance_of_action hs action (by simp [accepted])
  simp only [rules,isGroundInstance_cons,isGroundInstance_nil,or_false] at source
  rcases source with ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩
  all_goals simp [Rule.inst,Fact.inst,Connect.deep,Send.deep,Choose.deep,Tag.deep,Receive.deep,Rotate.deep,Reveal.deep,Advance.deep,RevealRead.deep,Repeat.deep,Term.inst_var,Term.inst_app,Msg.cls_app,accepted] at action
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := action
  simp only [Rule.inst,Fact.inst,Receive.deep,Term.inst_app,Term.inst_var,Msg.cls_app,List.map]
  exact ⟨_,rfl,.head _,.head _,rfl⟩

theorem readRetires {k : M} (hs : Fire S g U) (ha : readErased s d x k ∈ g.actions) :
    ∃ n, reader s d x n ∈ g.premises ∧ reader s d (advance x) first ∈ g.conclusions ∧ k = key x := by
  have hg := Theory.isGroundInstance_of_action hs ha (by simp [readErased])
  simp only [rules,isGroundInstance_cons,isGroundInstance_nil,or_false] at hg
  rcases hg with ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩
  all_goals simp [Rule.inst,Fact.inst,Connect.deep,Send.deep,Choose.deep,Tag.deep,Receive.deep,
    Rotate.deep,Reveal.deep,Advance.deep,RevealRead.deep,Repeat.deep,Term.inst_app,Term.inst_var,Msg.cls_app,readErased] at ha
  obtain ⟨rfl,rfl,rfl,rfl⟩ := ha
  simp only [Rule.inst,Fact.inst,Advance.deep,Term.inst_app,Term.inst_var,Msg.cls_app,List.map]
  exact ⟨_,.head _,.head _,rfl⟩

theorem readOutput (hs : Fire S g U) (out : reader s d x n ∈ g.conclusions) :
    (∀ a b, reader s d a b ∈ g.conclusions →
      Multiset.ofList g.conclusions (reader s d a b) = 1 ∧ a = x ∧ b = n) ∧
    ((frFact s ∈ g.premises ∧ x = start s d ∧ n = first) ∨
     (∃ y i, reader s d y i ∈ g.premises ∧
       ((x = y ∧ n = inc i) ∨ (x = advance y ∧ n = first) ∨ (x = y ∧ n = i)))) := by
  have hg := Theory.isGroundInstance_of_conclusion hs out
    (by simp [reader]) (by simp [reader]) (by simp [reader])
  simp only [rules,isGroundInstance_cons,isGroundInstance_nil,or_false] at hg
  rcases hg with ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩
  all_goals simp [Rule.inst,Fact.inst,Connect.deep,Send.deep,Choose.deep,Tag.deep,Receive.deep,
    Rotate.deep,Reveal.deep,Advance.deep,RevealRead.deep,Repeat.deep,Term.inst_app,Term.inst_var,Msg.cls_app,reader] at out
  · rcases out with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    all_goals
      refine ⟨?_,.inl ⟨List.Mem.head _,rfl,rfl⟩⟩
      simp [Rule.inst,Fact.inst,Connect.deep,Term.inst_var,Term.inst_app,
        Msg.cls_app,Multiset.ofList_apply,List.count_cons,reader,
        show MsgE.applySym (E := E) "client" ([] : List M) ≠ MsgE.applySym "server" [] from directions,
        show MsgE.applySym (E := E) "server" ([] : List M) ≠ MsgE.applySym "client" [] from Ne.symm directions]
  all_goals
    obtain ⟨rfl,rfl,rfl,rfl⟩ := out
    simp [Rule.inst,Fact.inst,Receive.deep,Advance.deep,RevealRead.deep,Term.inst_var,Term.inst_app,
      Msg.cls_app,Multiset.ofList_apply,List.count_cons,reader,advance,first,inc]
    refine ⟨_,_,⟨rfl,rfl⟩,?_⟩ <;> simp

theorem readPosition (s d : M) (hr : Reach seq S) : ReadState s d seq S := by
  induction hr with
  | empty => exact ⟨0,0,by simp,by simp,by simp [Multiset.empty],.inr ⟨rfl,rfl⟩⟩
  | @step seq S g U hr hs hf old =>
    obtain ⟨e,n,past,seen,held,live⟩ := old
    have progress : ∃ f j, (e < f ∨ e = f ∧ n ≤ j) ∧
        (0 < consumed (seq ++ [(g,U)]) (frFact s) ∨ f = 0 ∧ j = 0) ∧
        ∀ x b, 0 < U (reader s d x b) →
          U (reader s d x b) = 1 ∧ x = secret s d f ∧ b = counter j ∧
          0 < consumed (seq ++ [(g,U)]) (frFact s) := by
      by_cases existsOut : ∃ x b, reader s d x b ∈ g.conclusions
      case neg =>
        refine ⟨e,n,.inr ⟨rfl,Nat.le_refl _⟩,by rw [consumed_append]; omega,?_⟩
        intro x b pos
        have le : U (reader s d x b) ≤ S (reader s d x b) := by
          have none : reader s d x b ∉ g.conclusions := fun h => existsOut ⟨x,b,h⟩
          rw [hs.2.1]
          simp only [Multiset.union,Multiset.diff,Multiset.ofList_eq_zero none]
          omega
        obtain ⟨one,eq,hb,active⟩ := held x b (by omega)
        exact ⟨by omega,eq,hb,by rw [consumed_append]; omega⟩
      obtain ⟨x,b,out⟩ := existsOut
      obtain ⟨unique,source⟩ := readOutput hs out
      have fresh : ∃ f j, (e < f ∨ e = f ∧ n ≤ j) ∧ x = secret s d f ∧ b = counter j ∧
          0 < consumed (seq ++ [(g,U)]) (frFact s) ∧
          ∀ a i, S (reader s d a i) ≤ lfacts g.premises (reader s d a i) := by
        rcases source with ⟨fr,rfl,rfl⟩ | ⟨y,i,prev,hx⟩
        · have valid := hr.step hs hf
          have h := Nat.le_trans (valid.consumed_le_produced (frFact s))
            (valid.produced_fresh_le_one (Theory.noFreshConclusion (by decide)) _)
          have count : 0 < lfacts g.premises (frFact s) := lfacts_pos.mpr ⟨fr,rfl⟩
          rw [consumed_append,consumed_singleton] at h
          refine ⟨0,0,by omega,rfl,rfl,by rw [consumed_append,consumed_singleton]; omega,?_⟩
          intro a i
          by_cases pos : 0 < S (reader s d a i)
          · have := (held a i pos).2.2.2
            omega
          · omega
        · obtain ⟨one,hy,hi,active⟩ := held y i (hs.premise_mem prev)
          have clear : ∀ a b, S (reader s d a b) ≤ lfacts g.premises (reader s d a b) := by
            intro a b
            by_cases pos : 0 < S (reader s d a b)
            · obtain ⟨_,ha,hb,_⟩ := held a b pos
              rw [ha.trans hy.symm,hb.trans hi.symm,one]
              exact lfacts_pos.mpr ⟨prev,rfl⟩
            · omega
          rw [hy,hi] at hx
          rcases hx with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · exact ⟨e,n+1,by omega,rfl,rfl,by rw [consumed_append]; omega,clear⟩
          · exact ⟨e+1,0,by omega,rfl,rfl,by rw [consumed_append]; omega,clear⟩
          · exact ⟨e,n,by omega,rfl,rfl,by rw [consumed_append]; omega,clear⟩
      obtain ⟨f,j,mono,hx,hb,active,clear⟩ := fresh
      refine ⟨f,j,mono,.inl active,?_⟩
      intro a i pos
      have count : U (reader s d a i) = Multiset.ofList g.conclusions (reader s d a i) := by
        rw [hs.2.1]
        simp only [Multiset.union,Multiset.diff,Nat.sub_eq_zero_of_le (clear a i),Nat.zero_add]
      rw [count] at pos ⊢
      obtain ⟨one,eq,hi⟩ := unique a i (Multiset.ofList_pos.mp pos)
      exact ⟨one,eq.trans hx,hi.trans hb,active⟩
    obtain ⟨f,j,mono,active,next⟩ := progress
    refine ⟨f,j,?_,?_,next,active⟩
    · intro p hp a k ha
      rcases List.mem_append.mp hp with prev | recent
      · obtain ⟨r,hx,hk,lt⟩ := past _ prev a k ha
        exact ⟨r,hx,hk,by omega⟩
      obtain rfl := List.mem_singleton.mp recent
      obtain ⟨_,prem,out,hk⟩ := readRetires hs ha
      obtain ⟨_,eq,_,_⟩ := held _ _ (hs.premise_mem prem)
      obtain ⟨_,newEq,_,_⟩ := next _ _ (hs.conclusion_mem out)
      rw [eq] at newEq
      have fe := (sameKey (e := e+1) (j := f) (s := s) (d := d) (congrArg key newEq)).2.2
      exact ⟨e,eq,hk,by omega⟩
    · intro p hp k i v a m c t ha
      rcases List.mem_append.mp hp with prev | recent
      · obtain ⟨r,b,hk,hb,lt⟩ := seen _ prev _ _ _ _ _ _ _ ha
        exact ⟨r,b,hk,hb,by omega⟩
      obtain rfl := List.mem_singleton.mp recent
      obtain ⟨x,hk,prem,out,_⟩ := readsWith hs ha
      obtain ⟨_,hx,hi,_⟩ := held _ _ (hs.premise_mem prem)
      obtain ⟨_,hx',hi',_⟩ := next _ _ (hs.conclusion_mem out)
      rw [hi] at hi'
      have pos := sameCounter (n := n+1) (i := j) (congrArg (nonce x) hi')
      exact ⟨e,n,hk.trans (congrArg key hx),hi,by omega⟩

#print axioms readPosition

theorem erasureInfo {i : Nat} {k : M} (hr : Reach seq S) (hi : seq[i]? = some (g,U))
    (ha : erased s d x k ∈ g.actions) : ∃ e, x = secret s d e ∧ k = key x := by
  obtain ⟨prior,stepNow,_⟩ := hr.step_at hi
  obtain ⟨j,prem,_,hk⟩ := eraseStep stepNow ha
  obtain ⟨e,n,_,held,_⟩ := cursors s d prior
  exact ⟨e,(held x j (stepNow.premise_mem prem)).2.1,hk⟩

def installed (s d k : M) : F := ⟨"Installed",false,[s,d,k]⟩

theorem installationInfo {i : Nat} {k : M} (hr : Reach seq S) (hi : seq[i]? = some (g,U))
    (ha : installed s d k ∈ g.actions) : ∃ e, k = key (secret s d e) := by
  obtain ⟨prior,stepNow,_⟩ := hr.step_at hi
  have source := Theory.isGroundInstance_of_action stepNow ha (by simp [installed])
  simp only [rules,isGroundInstance_cons,isGroundInstance_nil,or_false] at source
  rcases source with ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨_,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩
  all_goals try solve | simp [Rule.inst,Fact.inst,Advance.deep,RevealRead.deep,Repeat.deep,installed] at ha
  all_goals simp [Rule.inst,Fact.inst,Connect.deep,Send.deep,Choose.deep,Tag.deep,Receive.deep,
    Rotate.deep,Reveal.deep,Term.inst_app,Term.inst_var,Msg.cls_app,installed] at ha
  · rcases ha with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> exact ⟨0,rfl⟩
  · obtain ⟨rfl,rfl,rfl⟩ := ha
    obtain ⟨e,he,_⟩ := erasureInfo (x := Msg.cls E (σ ⟨"x",.msg⟩))
      (s := Msg.cls E (σ ⟨"s",.msg⟩)) (d := Msg.cls E (σ ⟨"d",.msg⟩))
      (k := key (Msg.cls E (σ ⟨"x",.msg⟩))) hr hi (by simp [Rule.inst,Fact.inst,Rotate.deep,Term.inst_app,Term.inst_var,Msg.cls_app,erased,key])
    exact ⟨e+1,congrArg (fun o => key (advance o)) he⟩

theorem slotSource {k : M} (hs : Fire S g U) (out : slot s d k n ∈ g.conclusions) :
    installed s d (key k) ∈ g.actions ∨ ∃ j, slot s d k j ∈ g.premises := by
  have source := Theory.isGroundInstance_of_conclusion hs out
    (by simp [slot]) (by simp [slot]) (by simp [slot])
  simp only [rules,isGroundInstance_cons,isGroundInstance_nil,or_false] at source
  rcases source with ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨_,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩
  all_goals try solve | simp [Rule.inst,Fact.inst,Advance.deep,RevealRead.deep,Repeat.deep,slot] at out
  all_goals simp [Rule.inst,Fact.inst,Connect.deep,Send.deep,Choose.deep,Tag.deep,Receive.deep,
    Rotate.deep,Reveal.deep,Repeat.deep,Term.inst_app,Term.inst_var,Msg.cls_app,slot] at out
  · rcases out with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    all_goals left; simp [Rule.inst,Fact.inst,Connect.deep,Term.inst_app,Term.inst_var,Msg.cls_app,installed,key]
  all_goals
    obtain ⟨rfl,rfl,rfl,rfl⟩ := out
    simp [Rule.inst,Fact.inst,Send.deep,Choose.deep,Tag.deep,Rotate.deep,Reveal.deep,Repeat.deep,
      Term.inst_app,Term.inst_var,Msg.cls_app,slot,installed,key]

theorem slotInstalled {i : Nat} (hr : Reach seq S) (hi : seq[i]? = some (g,U))
    (pre : slot s d x n ∈ g.premises) :
    ∃ (j : Nat) (h : G) (V : St), seq[j]? = some (h,V) ∧ installed s d (key x) ∈ h.actions ∧ j < i := by
  induction i using Nat.strongRecOn generalizing g U n with
  | ind i ih =>
    obtain ⟨j,h,V,lt,hj,out⟩ := hr.premise_produced hi pre
    rcases slotSource (hr.step_at hj).2.1 out with ha | ⟨r,prem⟩
    · exact ⟨j,h,V,hj,ha,lt⟩
    obtain ⟨l,u,W,hl,ha,ll⟩ := ih j lt hj prem
    exact ⟨l,u,W,hl,ha,Nat.lt_trans ll lt⟩

theorem installedBeforeWrite : installation := by
  rw [installation,holds_allTraces_iff _ _ _ _ rfl]
  intro seq S hr _ θ _
  simp only [installation.deep]
  tamarin_sat
  rintro s _ d _ k _ n _ v _ m _ qi ⟨i,g,U,rfl,hi,wi⟩
  obtain ⟨y,prem,_,hy,_⟩ := writeStep (hr.step_at hi).2.1 wi
  obtain ⟨j,h,V,hj,ha,lt⟩ := slotInstalled hr hi prem
  rw [← hy] at ha
  exact ⟨(j : Rat)+1,⟨j,h,V,rfl,hj,ha⟩,stepTime_lt.mpr lt⟩

#print axioms installedBeforeWrite

-- Exposed and ReadExposed identify the endpoint that released its copy.
-- In both cases the corresponding local state must still be present.
theorem disclosureStep (hs : Fire S g U)
    (act : exposed s d x ∈ g.actions ∨ readExposed s d x ∈ g.actions) :
    (∃ a : Raw, InDomain deep.sig .msg a ∧ x = Msg.cls E a) ∧
    (((∃ n, slot s d x n ∈ g.premises) ∧ g.actions = [exposed s d x]) ∨
     ((∃ n, reader s d x n ∈ g.premises) ∧ g.actions = [readExposed s d x])) := by
  have hg : IsGroundInstance deep.sig deep.rules g := by
    rcases act with ha | ha
    · exact Theory.isGroundInstance_of_action hs ha (by simp [exposed])
    · exact Theory.isGroundInstance_of_action hs ha (by simp [readExposed])
  simp only [rules,isGroundInstance_cons,isGroundInstance_nil,or_false] at hg
  rcases hg with ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,sorted,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,sorted,rfl⟩ | ⟨σ,-,rfl⟩
  all_goals simp [Rule.inst,Fact.inst,Connect.deep,Send.deep,Choose.deep,Tag.deep,Receive.deep,
    Rotate.deep,Reveal.deep,Advance.deep,RevealRead.deep,Repeat.deep,Term.inst_var,exposed,readExposed] at act
  all_goals obtain ⟨rfl,rfl,rfl⟩ := act
  · exact ⟨⟨_,sorted ⟨"x",.msg⟩,rfl⟩,.inl ⟨⟨_,.head _⟩,rfl⟩⟩
  · exact ⟨⟨_,sorted ⟨"x",.msg⟩,rfl⟩,.inr ⟨⟨_,.head _⟩,rfl⟩⟩

theorem affected {t b : M} {p e : Nat} (mark : ¬ Safe s d e (secret t b p)) :
    s = t ∧ d = b ∧ p ≤ e := by
  apply Classical.byContradiction
  intro no
  apply mark
  intro path l le
  cases hv : view (.secrets s d) (secret t b p) path l with
  | false => rfl
  | true =>
    obtain ⟨st,db,pl⟩ := (viewSecret _ _ _ _ _ _ _).mp hv
    exact (no ⟨st,db,by omega⟩).elim

-- The secrecy and authentication proofs use the same exception. Compare the reveal with the
-- time of knowledge or acceptance and with erasure at that same endpoint.
def Event (seq : History) (f : F) (t : Rat) :=
  ∃ (i : Nat) (g : G) (U : St), t = (i : Rat)+1 ∧ seq[i]? = some (g,U) ∧ f ∈ g.actions

def Timely (seq : History) (s d k : M) (j : Nat) :=
  ∃ y : Raw, InDomain deep.sig .msg y ∧ ∃ q : Rat, q < (j : Rat)+1 ∧
    ((Event seq (exposed s d (Msg.cls E y)) q ∧
      ∀ a : Raw, InDomain deep.sig .msg a → ∀ t : Rat,
        Event seq (erased s d (Msg.cls E a) k) t → q < t) ∨
     (Event seq (readExposed s d (Msg.cls E y)) q ∧
      ∀ a : Raw, InDomain deep.sig .msg a → ∀ t : Rat,
        Event seq (readErased s d (Msg.cls E a) k) t → q < t))

theorem keyLeak {k : M} {j e : Nat} (hr : Reach seq S) (lost : Leaked (seq.take j) s d e)
    (hk : k = key (secret s d e)) : Timely seq s d k j := by
  obtain ⟨q,h,V,t,b,y,hq,hb,mark⟩ := lost
  rw [List.getElem?_take] at hq
  split at hq
  case isFalse => contradiction
  rename_i qj
  obtain ⟨prior,stepNow,_⟩ := hr.step_at hq
  obtain ⟨⟨a,built,rfl⟩,source⟩ := disclosureStep stepNow hb
  refine ⟨a,built,(q : Rat)+1,stepTime_lt.mpr qj,?_⟩
  rcases source with ⟨⟨n,prem⟩,acts⟩ | ⟨⟨n,prem⟩,acts⟩
  · obtain ⟨p,_,past,held,_⟩ := cursors t b prior
    obtain ⟨_,hy,_,_⟩ := held _ n (stepNow.premise_mem prem)
    rw [hy] at mark
    obtain ⟨rfl,rfl,le⟩ := affected mark
    refine .inl ⟨⟨q,h,V,rfl,hq,by rw [acts]; exact .head _⟩,?_⟩
    rintro z _ ti ⟨i,g,U,rfl,hi,ha⟩
    apply stepTime_lt.mpr
    rcases Nat.lt_trichotomy q i with lt | eq | gt
    · exact lt
    · subst q
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hi.symm.trans hq))
      simp [acts,exposed,erased] at ha
    · have mem : (g,U) ∈ seq.take q := List.mem_of_getElem? (i := i) (by simp [gt,hi])
      obtain ⟨r,er,lt⟩ := (past _ mem).2 _ _ ha
      obtain ⟨_,_,_,keyEq⟩ := eraseStep (hr.step_at hi).2.1 ha
      rw [er] at keyEq
      have := (sameKey (keyEq.symm.trans hk)).2.2
      omega
  · obtain ⟨p,_,past,_,held,_⟩ := readPosition t b prior
    obtain ⟨_,hy,_,_⟩ := held _ n (stepNow.premise_mem prem)
    rw [hy] at mark
    obtain ⟨rfl,rfl,le⟩ := affected mark
    refine .inr ⟨⟨q,h,V,rfl,hq,by rw [acts]; exact .head _⟩,?_⟩
    rintro z _ ti ⟨i,g,U,rfl,hi,ha⟩
    apply stepTime_lt.mpr
    rcases Nat.lt_trichotomy q i with lt | eq | gt
    · exact lt
    · subst q
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hi.symm.trans hq))
      simp [acts,readExposed,readErased] at ha
    · have mem : (g,U) ∈ seq.take q := List.mem_of_getElem? (i := i) (by simp [gt,hi])
      obtain ⟨r,er,keyEq,lt⟩ := past _ mem _ _ ha
      rw [er] at keyEq
      have := (sameKey (keyEq.symm.trans hk)).2.2
      omega

#print axioms keyLeak

theorem markKnowledge {j : Nat} {m : M} {e : Nat} (hr : Reach seq S)
    (hj : seq[j]? = some (g,U)) (known : (⟨"K",false,[m]⟩ : F) ∈ g.actions)
    (mark : view (.secrets s d) m [] e = true) : Leaked (seq.take j) s d e := by
  obtain ⟨prior,stepNow,_⟩ := hr.step_at hj
  have observed := Theory.known_of_action (by decide) stepNow known
  apply Classical.byContradiction
  intro absent
  have invisible := network prior m (.inl observed) s d e absent [] e (Nat.le_refl e)
  rw [mark] at invisible
  contradiction

-- The erasure may have happened at either endpoint. Secrecy accounts
-- separately for the lifetime of the two copies.
theorem eitherErasure {k : M} {i : Rat} (hr : Reach seq S)
    (ha : Event seq (erased s d x k) i ∨ Event seq (readErased s d x k) i) :
    ∃ e, x = secret s d e ∧ k = key x := by
  rcases ha with ⟨_,_,_,_,hi,act⟩ | ⟨_,_,_,_,hi,act⟩
  · exact erasureInfo hr hi act
  · obtain ⟨prior,hs,_⟩ := hr.step_at hi
    obtain ⟨j,prem,_,hk⟩ := readRetires hs act
    obtain ⟨e,_,_,_,held,_⟩ := readPosition s d prior
    exact ⟨e,(held x j (hs.premise_mem prem)).2.1,hk⟩

theorem keys : erasedKey := by
  rw [erasedKey,holds_allTraces_iff _ _ _ _ rfl]
  intro seq S hr _ θ _
  simp only [erasedKey.deep]
  tamarin_sat
  rintro s _ d _ x _ k _ qi qj ⟨ha,known⟩
  obtain ⟨e,he,hk⟩ := eitherErasure (s := Msg.cls E s) (d := Msg.cls E d)
    (x := Msg.cls E x) (k := Msg.cls E k) (i := qi) hr ha
  have lostX := (viewSecret (Msg.cls E s) (Msg.cls E d) _ _ e e []).mpr ⟨rfl,rfl,rfl⟩
  rcases known with ⟨j,h,V,rfl,hj,act⟩ | ⟨j,h,V,rfl,hj,act⟩
  · have lost := markKnowledge hr hj act (by rw [he]; exact lostX :
        view (.secrets (Msg.cls E s) (Msg.cls E d)) (Msg.cls E x) [] e = true)
    exact keyLeak hr lost (hk.trans (congrArg key he))
  · have lost := markKnowledge hr hj act (by rw [hk,viewKey,he]; exact lostX :
        view (.secrets (Msg.cls E s) (Msg.cls E d)) (Msg.cls E k) [] e = true)
    exact keyLeak hr lost (hk.trans (congrArg key he))

#print axioms keys

theorem protectsKey : hashSecrecy := by
  rw [hashSecrecy,holds_allTraces_iff _ _ _ _ rfl]
  intro seq S hr _ θ _
  simp only [hashSecrecy.deep]
  tamarin_sat
  rintro s _ d _ k _ qi qj ⟨⟨i,g,U,rfl,hi,wi⟩,known⟩
  obtain ⟨e,hy⟩ := installationInfo hr hi wi
  rcases known with ⟨j,h,V,rfl,hj,act⟩ | ⟨j,h,V,rfl,hj,act⟩
  · have lost := markKnowledge hr hj act (s := Msg.cls E s) (d := Msg.cls E d) (e := e)
      (by rw [Msg.cls_app]; simp only [List.map]; change view _ (mult (Msg.cls E k)) [] _ = true; rw [viewH,hy,viewKey]; exact (viewSecret _ _ _ _ _ _ _).mpr ⟨rfl,rfl,rfl⟩)
    exact keyLeak hr lost hy
  · have lost := markKnowledge hr hj act (s := Msg.cls E s) (d := Msg.cls E d) (e := e)
      (by rw [hy,viewKey]; exact (viewSecret _ _ _ _ _ _ _).mpr ⟨rfl,rfl,rfl⟩)
    exact keyLeak hr lost hy

#print axioms protectsKey

def mul (h x : M) : M := MsgE.applySym "mul" [h,x]
def nilblock : M := MsgE.applySym "nilblock" []
def toField (x : M) : M := MsgE.applySym "toField" [x]
def mask (o s : M) := MsgE.applySym "tagPad" [key o,s]
def lengths : M := MsgE.applySym "lengths" []
def serial (k v x y : M) : M :=
  let h := mult k
  fieldXor (mul h (fieldXor (mul h (fieldXor (mul h (toField x)) (toField y))) lengths))
    (MsgE.applySym "tagPad" [k,v])
def batched (k v x y : M) : M :=
  let h := mult k
  fieldXor (mul h (fieldXor (fieldXor (mul h (mul h (toField x))) (mul h (toField y))) lengths))
    (MsgE.applySym "tagPad" [k,v])

theorem linear (h a b : M) : (mul h (fieldXor a b)) = (fieldXor (mul h a) (mul h b)) := by
  obtain ⟨h, rfl⟩ := Quotient.exists_rep h
  obtain ⟨a, rfl⟩ := Quotient.exists_rep a
  obtain ⟨b, rfl⟩ := Quotient.exists_rep b
  have member : (⟨.app "mul" [.var 0, .app "fieldXor" [.var 1, .var 2]], .app "fieldXor" [.app "mul" [.var 0, .var 1], .app "mul" [.var 0, .var 2]]⟩ : Equation) ∈ E := by decide
  have law := Msg.cls_eq_iff.mpr (EqE.inst (FreshValue := FV) (PublicConstant := PV) member (fun n => if n = 0 then h else if n = 1 then a else b))
  simp only [EquationTerm.inst_app, EquationTerm.inst_var, List.map, Msg.cls_app] at law
  exact law

theorem addAssoc (a b c : M) : (fieldXor (fieldXor a b) c) = (fieldXor a (fieldXor b c)) := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep a
  obtain ⟨b, rfl⟩ := Quotient.exists_rep b
  obtain ⟨c, rfl⟩ := Quotient.exists_rep c
  have member : (⟨.app "fieldXor" [.app "fieldXor" [.var 0, .var 1], .var 2], .app "fieldXor" [.var 0, .app "fieldXor" [.var 1, .var 2]]⟩ : Equation) ∈ E := by decide
  have law := Msg.cls_eq_iff.mpr (EqE.inst (FreshValue := FV) (PublicConstant := PV) member (fun n => if n = 0 then a else if n = 1 then b else c))
  simp only [EquationTerm.inst_app, EquationTerm.inst_var, List.map, Msg.cls_app] at law
  exact law

theorem addComm (a b : M) : (fieldXor a b) = (fieldXor b a) := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep a
  obtain ⟨b, rfl⟩ := Quotient.exists_rep b
  have member : (⟨.app "fieldXor" [.var 0, .var 1], .app "fieldXor" [.var 1, .var 0]⟩ : Equation) ∈ E := by decide
  have law := Msg.cls_eq_iff.mpr (EqE.inst (FreshValue := FV) (PublicConstant := PV) member (fun n => if n = 0 then a else b))
  simp only [EquationTerm.inst_app, EquationTerm.inst_var, List.map, Msg.cls_app] at law
  exact law

theorem addZero (a : M) : (fieldXor a nilblock) = a := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep a
  have member : (⟨.app "fieldXor" [.var 0, .app "nilblock" []], .var 0⟩ : Equation) ∈ E := by decide
  have law := Msg.cls_eq_iff.mpr (EqE.inst (FreshValue := FV) (PublicConstant := PV) member (fun _ =>  a))
  simp only [EquationTerm.inst_app, EquationTerm.inst_var, List.map, Msg.cls_app] at law
  exact law

theorem cancel (a : M) : (fieldXor a a) = nilblock := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep a
  have member : (⟨.app "fieldXor" [.var 0, .var 0], .app "nilblock" []⟩ : Equation) ∈ E := by decide
  have law := Msg.cls_eq_iff.mpr (EqE.inst (FreshValue := FV) (PublicConstant := PV) member (fun _ =>  a))
  simp only [EquationTerm.inst_app, EquationTerm.inst_var, List.map, Msg.cls_app] at law
  exact law

theorem onZero (h : M) : (mul h nilblock) = nilblock := by
  obtain ⟨h, rfl⟩ := Quotient.exists_rep h
  have member : (⟨.app "mul" [.var 0, .app "nilblock" []], .app "nilblock" []⟩ : Equation) ∈ E := by decide
  have law := Msg.cls_eq_iff.mpr (EqE.inst (FreshValue := FV) (PublicConstant := PV) member (fun _ =>  h))
  simp only [EquationTerm.inst_app, EquationTerm.inst_var, List.map, Msg.cls_app] at law
  exact law


theorem toFieldSum (a b : M) : (toField (fieldXor a b)) = (fieldXor (toField a) (toField b)) := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep a
  obtain ⟨b, rfl⟩ := Quotient.exists_rep b
  have member : (⟨.app "toField" [.app "fieldXor" [.var 0, .var 1]], .app "fieldXor" [.app "toField" [.var 0], .app "toField" [.var 1]]⟩ : Equation) ∈ E := by decide
  have law := Msg.cls_eq_iff.mpr (EqE.inst (FreshValue := FV) (PublicConstant := PV) member (fun n => if n = 0 then a else b))
  simp only [EquationTerm.inst_app, EquationTerm.inst_var, List.map, Msg.cls_app] at law
  exact law

theorem calculation (o s x y : M) : batched o s x y = serial o s x y := by
  simp only [batched,serial]
  rw [linear (mult o) (mul (mult o) (toField x)) (toField y)]

theorem unpad (m r : M) : fieldXor (fieldXor m r) r = m := by
  rw [addAssoc,cancel,addZero]

theorem zeroAdd (a : M) : fieldXor nilblock a = a := by rw [addComm, addZero]

theorem cancel_eq (a b : M) (h : fieldXor a b = nilblock) : a = b := by
  have eq := congrArg (fieldXor a) h
  rwa [← addAssoc, cancel, zeroAdd, addZero, eq_comm] at eq

def foldBlocks (h acc : M) (xs : List M) : M :=
  xs.foldl (fun u x => mul h (fieldXor u x)) acc

def advanceHash (h : M) : Nat → M → M
  | 0, u => u
  | n + 1, u => advanceHash h n (mul h u)

theorem splitAcc (h u v : M) (xs : List M) :
    foldBlocks h (fieldXor u v) xs = fieldXor (advanceHash h xs.length u) (foldBlocks h v xs) := by
  induction xs generalizing u v with
  | nil => rfl
  | cons x xs ih =>
    change foldBlocks h (mul h (fieldXor (fieldXor u v) x)) xs =
      fieldXor (advanceHash h xs.length (mul h u)) (foldBlocks h (mul h (fieldXor v x)) xs)
    rw [addAssoc, linear, ih]

theorem chunkSplit (h : M) (xs ys : List M) :
    foldBlocks h nilblock (xs ++ ys) =
      fieldXor (advanceHash h ys.length (foldBlocks h nilblock xs)) (foldBlocks h nilblock ys) := by
  have join : foldBlocks h nilblock (xs ++ ys) = foldBlocks h (foldBlocks h nilblock xs) ys :=
    List.foldl_append
  rw [join, ← splitAcc, addZero]

#print axioms chunkSplit


theorem twoBlock (h a b pad : M) :
    fieldXor (mul h (fieldXor (mul h a) b)) pad =
      fieldXor (fieldXor (mul h (mul h a)) (mul h b)) pad := by
  rw [linear]

theorem addLeftComm (a b c : M) : fieldXor a (fieldXor b c) = fieldXor b (fieldXor a c) := by
  rw [← addAssoc, addComm a b, addAssoc]

/-- Three equal summands leave one. This is the only step of the forbidden
    attack that uses the characteristic of GF(2^128). -/
theorem shuffle (q x y : M) : fieldXor (fieldXor q x) (fieldXor q y) = fieldXor x y := by
  rw [addAssoc, addLeftComm x q y, ← addAssoc, cancel, zeroAdd]

theorem regroup (a c l r : M) : fieldXor (fieldXor (fieldXor a c) l) r = fieldXor (fieldXor (fieldXor a l) r) c := by
  rw [addAssoc a c l, addComm c l, ← addAssoc a l c, addAssoc (fieldXor a l) c r, addComm c r,
    ← addAssoc (fieldXor a l) r c]

/-- The part of a one-block tag that the ciphertext does not reach. -/
def tagBase (k v x : M) : M :=
  fieldXor (fieldXor (mul (mult k) (mul (mult k) (mul (mult k) (toField x)))) (mul (mult k) lengths))
    (MsgE.applySym "tagPad" [k,v])
/-- The ciphertext block weighted by the square of the hash subkey. -/
def weighted (k y : M) : M := mul (mult k) (mul (mult k) (toField y))

theorem tagSpread (k v x y : M) : batched k v x y = fieldXor (tagBase k v x) (weighted k y) := by
  simp only [batched,tagBase,weighted]
  rw [linear, linear, regroup]

theorem blockSpread (k y1 y2 y3 : M) :
    weighted k (fieldXor (fieldXor y1 y2) y3) =
      fieldXor (fieldXor (weighted k y1) (weighted k y2)) (weighted k y3) := by
  simp only [weighted]
  rw [toFieldSum, toFieldSum, linear, linear, linear, linear]

/-- Joux's forbidden attack in one identity. Three tags under one key and one
    nonce differ only in the weighted ciphertext, and GHASH is linear there,
    so their XOR is the tag of the XOR of the three ciphertexts. -/
theorem threeTags (k v x y1 y2 y3 : M) :
    fieldXor (fieldXor (batched k v x y1) (batched k v x y2)) (batched k v x y3) =
      batched k v x (fieldXor (fieldXor y1 y2) y3) := by
  rw [tagSpread, tagSpread, tagSpread, tagSpread, blockSpread, shuffle, addLeftComm]

#print axioms calculation
#print axioms twoBlock
#print axioms threeTags

namespace Record

/- A trace supplies a mathematical table of issued records. This table is
   used only in the proof. The receive rule has no access to its entries. -/
/-- For a fixed traffic secret each nonce determines at most one row.
    The row records the header, ciphertext and whether the plaintext is private. -/
structure Table where
  owner : M
  row : M → M × M × Bool
  /-- Set once this key has reused a record nonce. The row is then no longer
      a function of the nonce, so the polynomial slots carry no information.
      The key bit still does, which is what record secrecy uses. -/
  loose : Bool

def marks (R : Table) (o : M) : Bool := by
  classical
  exact decide (o = R.owner)

theorem ownMark (R : Table) : marks R R.owner = true := by simp [marks]

structure Cell where
  key : Bool
  plain : M
  first : M
  second : M
  third : M

def clear : Cell := ⟨false,nilblock,nilblock,nilblock,nilblock⟩
def flag (b : Bool) : Cell := ⟨b,nilblock,nilblock,nilblock,nilblock⟩
def mix (u v : Cell) : Cell :=
  ⟨u.key ^^ v.key, fieldXor u.plain v.plain, fieldXor u.first v.first, fieldXor u.second v.second, fieldXor u.third v.third⟩
def shift (b : Bool) (v : Cell) : Cell :=
  if b then ⟨false,nilblock,v.plain,v.first,v.second⟩ else clear

theorem mixAssoc (u v w : Cell) : mix (mix u v) w = mix u (mix v w) := by
  simp only [mix, Bool.xor_assoc, addAssoc]

theorem mixComm (u v : Cell) : mix u v = mix v u := by
  simp only [mix, Bool.xor_comm, addComm]

theorem mixClear (u : Cell) : mix u clear = u := by
  simp [mix, clear, addZero]

theorem mixSelf (u : Cell) : mix u u = clear := by
  simp [mix, clear, cancel]

theorem shiftMix (b : Bool) (u v : Cell) :
    shift b (mix u v) = mix (shift b u) (shift b v) := by
  cases b <;> simp [shift, mix, clear, cancel]

theorem shiftClear (b : Bool) : shift b clear = clear := by
  cases b <;> rfl

/-- The reading of a block keeps the message in the plain field, where mix
    adds. Once the key has reused a nonce the reading carries nothing. -/
def blockCell (R : Table) (m : M) : Cell :=
  if R.loose then clear else ⟨false,m,nilblock,nilblock,nilblock⟩

/-- The other fields of a block cell stay empty, so reading an XOR is the XOR
    of the readings: this is the GF(2^128) injection equation in cell form. -/
theorem mixBlock (R : Table) (a b : M) :
    blockCell R (fieldXor a b) = mix (blockCell R a) (blockCell R b) := by
  by_cases slack : R.loose = true
  · simp [blockCell,slack,mix,clear,addZero]
  · simp only [Bool.not_eq_true] at slack
    simp [blockCell,slack,mix,addZero]

theorem blockClear (R : Table) (m : M) :
    (blockCell R m).key = false ∧ (blockCell R m).first = nilblock ∧
      (blockCell R m).second = nilblock ∧ (blockCell R m).third = nilblock := by
  unfold blockCell
  split <;> exact ⟨rfl,rfl,rfl,rfl⟩

-- Paths account for the always-available public pair constructor and projections.
abbrev Path := List Bool
abbrev View := Path → Cell
abbrev Decorated := M × View

def readOp (R : Table) (f : String) (xs : List Decorated) : View :=
  match f, xs with
  | "pair", [x,y] => fun
    | [] => clear
    | false :: p => x.2 p
    | true :: p => y.2 p
  | "fst", [x] => fun p => x.2 (false :: p)
  | "snd", [x] => fun p => x.2 (true :: p)
  | "fieldXor", [x,y] => fun p => mix (x.2 p) (y.2 p)
  | "mul", [h,x] => fun p => shift (h.2 []).key (x.2 p)
  | "writeKey", [o] | "privateBlock", [o,_] => fun _ => flag (marks R o.1)
  | "multiplier", [k] => fun _ => flag (k.2 []).key
  | "textPad", [k,s] => fun _ => flag ((k.2 []).key && (R.row s.1).2.2)
  | "toField", [x] => fun _ => blockCell R x.1
  | "tagPad", [k,s] => fun _ => if (k.2 []).key && !R.loose then
      ⟨false,nilblock,nilblock,(R.row s.1).2.1,(R.row s.1).1⟩ else clear
  | _, _ => fun _ => clear

def algebra (R : Table) : EquationModel FV PV Decorated where
  fresh n := (Msg.cls E (.fresh n), fun _ => clear)
  pub n := (Msg.cls E (.pub n), fun _ => clear)
  app f xs := (MsgE.applySym f (xs.map Prod.fst), readOp R f.text xs)

/- Each decorated message keeps its actual quotient class. -/
mutual
  theorem value (R : Table) : ∀ m : Raw, ((algebra R).eval m).1 = Msg.cls E m
    | .fresh _ | .pub _ => rfl
    | .var v => nomatch v
    | .app f xs => by
        change MsgE.applySym f (((algebra R).evalList xs).map Prod.fst) = _
        rw [values, Msg.cls_app]
  theorem values (R : Table) : ∀ xs : List Raw,
      ((algebra R).evalList xs).map Prod.fst = xs.map (Msg.cls E)
    | [] => rfl
    | x :: xs => by simp only [EquationModel.evalList, List.map_cons, value R x, values R xs]
end

/-- The view respects *every* equation, including pair projections, even
    when arguments are arbitrary terms containing private subexpressions. -/
theorem respects (R : Table) : (algebra R).Respects E := by
  intro e he θ
  apply Prod.ext
  · rw [value, value]
    exact Msg.cls_eq_iff.mpr (EqE.inst he θ)
  change e ∈ [E[0], E[1], E[2], E[3], E[4], E[5], E[6], E[7], E[8]] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  funext p
  let c (i : Nat) := ((algebra R).eval (θ i)).2 p
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · exact mixAssoc (c 0) (c 1) (c 2)
  · exact mixComm (c 0) (c 1)
  · exact mixClear (c 0)
  · exact mixSelf (c 0)
  · exact shiftMix (((algebra R).eval (θ 0)).2 []).key (c 1) (c 2)
  · exact shiftClear (((algebra R).eval (θ 0)).2 []).key
  -- A block cell carries the message itself, and mix adds those messages.
  · exact mixBlock R ((algebra R).eval (θ 0)).1 ((algebra R).eval (θ 1)).1

def view (R : Table) (m : M) : View := ((algebra R).onClass (respects R) m).2

theorem view_app (R : Table) (f : FunctionSymbolName) (xs : List M) :
    view R (MsgE.applySym f xs) = readOp R f.text (xs.map fun m => (m, view R m)) := by
  obtain ⟨raw, rfl⟩ : ∃ raw : List Raw, xs = raw.map (Msg.cls E) := by
    induction xs with
    | nil => exact ⟨[], rfl⟩
    | cons x xs ih =>
      obtain ⟨t, rfl⟩ := Quotient.exists_rep x
      obtain ⟨ts, rfl⟩ := ih
      exact ⟨t :: ts, rfl⟩
  rw [← Msg.cls_app]
  change readOp R f.text ((algebra R).evalList raw) = _
  rw [EquationModel.evalList_eq_map, List.map_map]
  apply congrArg (readOp R f.text)
  apply List.map_congr_left
  intro t _
  exact Prod.ext (value R t) rfl

def Clear (u : View) : Prop :=
  ∀ p, (u p).key = false ∧ (u p).first = nilblock ∧ (u p).second = nilblock ∧ (u p).third = nilblock
def Safe (R : Table) (m : M) : Prop := Clear (view R m)

theorem viewKey (R : Table) (o : M) : view R (key o) = fun _ => flag (marks R o) := by
  rw [key,view_app]
  rfl

theorem viewPlain (R : Table) (o s : M) : view R (payload o s) = fun _ => flag (marks R o) := by
  rw [payload,view_app]
  rfl

theorem viewH (R : Table) (o : M) : view R (mult (key o)) = fun _ => flag (marks R o) := by
  rw [mult,view_app]
  simp only [List.map,viewKey]
  rfl

theorem viewPad (R : Table) (o s : M) :
    view R (pad (key o) s) = fun _ => flag (marks R o && (R.row s).2.2) := by
  rw [pad,view_app]
  simp only [List.map,viewKey]
  rfl

theorem viewMask (R : Table) (o s : M) :
    view R (mask o s) = fun _ => if marks R o && !R.loose then
      ⟨false,nilblock,nilblock,(R.row s).2.1,(R.row s).1⟩ else clear := by
  rw [mask,view_app]
  simp only [List.map,viewKey]
  rfl

theorem viewFieldXor (R : Table) (x y : M) :
    view R (fieldXor x y) = fun p => mix (view R x p) (view R y p) := by
  rw [fieldXor,view_app]
  rfl

theorem viewMul (R : Table) (o v : M) :
    view R (mul (mult (key o)) v) = fun p => shift (marks R o) (view R v p) := by
  rw [mul,view_app]
  simp only [List.map,viewH]
  rfl

theorem viewToField (R : Table) (m : M) :
    view R (toField m) = fun _ => blockCell R m := by
  rw [toField,view_app]
  rfl

theorem viewLengths (R : Table) : view R lengths = fun _ => clear := by
  rw [lengths,view_app]
  rfl

theorem tagSafe (R : Table) (o s x y : M) : Safe R (batched (key o) s x y) ↔
    (R.loose = false → o = R.owner → (R.row s).1 = x ∧ (R.row s).2.1 = y) := by
  unfold Safe Clear batched
  change Clear (view R (fieldXor (mul (mult (key o)) (fieldXor (fieldXor (mul (mult (key o)) (mul (mult (key o)) (toField x))) (mul (mult (key o)) (toField y))) lengths)) (mask o s))) ↔ _
  simp only [Clear,viewMul,viewFieldXor,viewToField,viewLengths,viewMask,blockCell]
  by_cases slack : R.loose = true
  · simp [slack,shift,mix,clear,addZero]
  · simp only [Bool.not_eq_true] at slack
    by_cases marked : o = R.owner
    · subst o
      simp [ownMark,slack,shift,mix,clear,addZero,zeroAdd]
      constructor
      · rintro ⟨fy,fx⟩
        exact ⟨(cancel_eq x _ fx).symm,(cancel_eq y _ fy).symm⟩
      · rintro ⟨xa,yb⟩
        rw [xa,yb]
        exact ⟨cancel y,cancel x⟩
    · have bit : marks R o = false := by simp [marks,marked]
      simp [bit,slack,shift,mix,clear,addZero,marked]

theorem publicOp (R : Table) (f : String) (xs : List Decorated)
    (hk : ∀ a ∈ xs, a.1 ≠ R.owner) (hm : f ≠ "privateBlock") (safe : ∀ a ∈ xs, Clear a.2) :
    Clear (readOp R f xs) := by
  unfold readOp
  split
  · rename_i x y
    intro p
    cases p with
    | nil => exact ⟨rfl,rfl,rfl,rfl⟩
    | cons b p =>
      cases b
      · exact safe x (by simp) p
      · exact safe y (by simp) p
  · rename_i x
    exact fun p => safe x (by simp) (false :: p)
  · rename_i x
    exact fun p => safe x (by simp) (true :: p)
  · rename_i x y
    intro p
    obtain ⟨h1,h2,h3,h4⟩ := safe x (by simp) p
    obtain ⟨k1,k2,k3,k4⟩ := safe y (by simp) p
    simp [mix,h1,h2,h3,h4,k1,k2,k3,k4,addZero]
  · rename_i h x
    intro p
    rw [(safe h (by simp) []).1]
    exact ⟨rfl,rfl,rfl,rfl⟩
  · rename_i x
    have ne := hk x (by simp)
    simp [Clear,flag,marks,ne]
  · exact (hm rfl).elim
  · rename_i k
    intro p
    rw [(safe k (by simp) []).1]
    exact ⟨rfl,rfl,rfl,rfl⟩
  · rename_i k s
    intro p
    rw [(safe k (by simp) []).1]
    exact ⟨rfl,rfl,rfl,rfl⟩
  · rename_i x
    exact fun _ => blockClear R x.1
  · rename_i k s
    intro p
    rw [(safe k (by simp) []).1]
    exact ⟨rfl,rfl,rfl,rfl⟩
  · exact fun _ => ⟨rfl,rfl,rfl,rfl⟩

def Good (s d : M) (e : Nat) (R : Table) (m : M) : Prop :=
  Ghash.Safe s d e m ∧ Safe R m

theorem closed (s d : M) (e : Nat) (R : Table) (owner : R.owner = secret s d e) :
    DeductionClosed deep.sig (Good s d e R) where
  pub p := ⟨(Ghash.closed s d e).pub p,fun _ => ⟨rfl,rfl,rfl,rfl⟩⟩
  nat h := by cases h
  app f hf pub det args len h := by
    refine ⟨(Ghash.closed s d e).app f hf pub det args len (fun a ha => (h a ha).1),?_⟩
    have allowed : deep.sig.funs.all (fun a => a.priv || a.name.text != "privateBlock") = true := by decide
    have good := List.all_eq_true.mp allowed f hf
    simp [pub] at good
    rw [Msg.cls_app]
    unfold Safe
    rw [view_app]
    apply publicOp _ _ _ _ good
    all_goals
      intro a ha
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
    · exact (h t ht).2
    · intro equal
      change Msg.cls E t = R.owner at equal
      have clean := (h t ht).1 [] e (Nat.le_refl e)
      rw [equal,owner,(viewSecret s d s d e e []).mpr ⟨rfl,rfl,rfl⟩] at clean
      contradiction
  dest _ _ _ _ _ h := by cases h
  elem _ h := by rcases h with ⟨h,_⟩ | ⟨_,h,_⟩ <;> cases h

def sent (s d k n v a m c t : M) : F := ⟨"Sent",false,[s,d,k,n,v,a,m,c,t]⟩
def extra (b tagged : Bool) (s d k n v m : M) : F :=
  ⟨if b then "Protected" else if tagged then "Tagged" else "Chosen",false,[s,d,k,n,v,m]⟩

def rowActions (s d k n v a m c : M) (b tagged : Bool) : List F :=
  [wrote s d k n v m,sent s d k n v a m c (serial k v a c),extra b tagged s d k n v m]

def Issued (seq : History) (k v a c : M) (b : Bool) : Prop :=
  ∃ (i : Nat) (g : G) (U : St) (s d n m : M), seq[i]? = some (g,U) ∧
    ∃ tagged, g.actions = rowActions s d k n v a m c b tagged

def Fits (seq : History) (R : Table) : Prop :=
  (∀ v a c b, Issued seq (key R.owner) v a c b → R.row v = (a,c,b)) ∧
  (R.loose = false → Quiet seq R.owner)

theorem Fits.prefix {seq : History} {R : Table} {a} (h : Fits (seq ++ [a]) R) : Fits seq R := by
  refine ⟨?_,fun tight => (h.2 tight).prefix⟩
  rintro v x y b ⟨i,g,U,s,d,n,m,hi,act⟩
  have lt := (List.getElem?_eq_some_iff.mp hi).1
  exact h.1 v x y b ⟨i,g,U,s,d,n,m,by rw [List.getElem?_append_left lt, hi],act⟩

-- The three send rules share a counter. The table therefore remains
-- a function when the adversary chooses plaintexts and ciphertexts.
theorem hasTable {seq : History} {S} (hr : Reach seq S) (o : M) (fallback : M)
    (L : Bool) (calm : L = false → Quiet seq o) :
    ∃ R, Fits seq R ∧ R.owner = o ∧ R.loose = L ∧
      ∀ v, (R.row v).1 = fallback ∨ ∃ a c b, Issued seq (key o) v a c b := by
  classical
  have pick : ∀ v, ∃ row : M × M × Bool, (∀ a c b, Issued seq (key o) v a c b → row = (a,c,b)) ∧
      (row.1 = fallback ∨ ∃ a c b, Issued seq (key o) v a c b) := by
    intro v
    by_cases issued : ∃ a c b, Issued seq (key o) v a c b
    · obtain ⟨x,y,b,i,g,U,s,d,n,m,hi,tag,ai⟩ := issued
      refine ⟨(x,y,b),?_,.inr ⟨x,y,b,i,g,U,s,d,n,m,hi,tag,ai⟩⟩
      rintro u w c ⟨j,g',V,t,h,l,f,hj,tag2,aj⟩
      have wi : wrote s d (key o) n v m ∈ g.actions := by rw [ai]; exact List.Mem.head _
      have wj : wrote t h (key o) l v f ∈ g'.actions := by rw [aj]; exact List.Mem.head _
      have eq := Nat.le_antisymm (Nat.le_of_not_lt (noPrevious hr hj hi wj wi))
        (Nat.le_of_not_lt (noPrevious hr hi hj wi wj))
      subst j
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hi.symm.trans hj))
      rw [ai] at aj
      cases b <;> cases c <;> cases tag <;> cases tag2 <;>
        simp [rowActions,wrote,sent,extra] at aj <;> simp [aj]
    · exact ⟨(fallback,nilblock,false),fun x y b h => (issued ⟨x,y,b,h⟩).elim,.inl rfl⟩
  exact ⟨⟨o,fun v => (pick v).choose,L⟩,⟨fun v => (pick v).choose_spec.1,calm⟩,rfl,rfl,
    fun v => (pick v).choose_spec.2⟩

def Guard (seq : History) (m : M) : Prop :=
  ∀ s d e R, R.owner = secret s d e → Fits seq R → ¬ Leaked seq s d e → Good s d e R m

theorem guardClosed (seq : History) : DeductionClosed deep.sig (Guard seq) where
  pub p s d e R owner _ _ := (closed s d e R owner).pub p
  nat h := by cases h
  app f hf pub det args len h s d e R owner ok live :=
    (closed s d e R owner).app f hf pub det args len
      (fun a ha => h a ha s d e R owner ok live)
  dest _ _ _ _ _ h := by cases h
  elem _ h := by rcases h with ⟨h,_⟩ | ⟨_,h,_⟩ <;> cases h

theorem safeText {R : Table} {o s a c n : M} (row : o = R.owner → R.row s = (a,c,true)) :
    Safe R (fieldXor (payload o n) (pad (key o) s)) := by
  by_cases same : o = R.owner
  · simp [Safe,Clear,viewFieldXor,viewPlain,viewPad,row same,flag,mix,addZero]
  · have bit : marks R o = false := by simp [marks,same]
    simp [Safe,Clear,viewFieldXor,viewPlain,viewPad,bit,flag,mix,addZero]

theorem safeChosen {R : Table} {o s a c m : M} (row : o = R.owner → R.row s = (a,c,false))
    (ok : Safe R m) : Safe R (fieldXor m (pad (key o) s)) := by
  unfold Safe Clear
  intro p
  rw [viewFieldXor,viewPad]
  have zero : (marks R o && (R.row s).2.2) = false := by
    by_cases same : o = R.owner
    · simp [row same]
    · simp [marks,same]
  simpa only [zero,show flag false = clear from rfl, mixClear] using ok p

theorem network {seq : History} {S} (hr : Reach seq S) :
    ∀ m, Known S m → Guard seq m := by
  refine hr.knowledge_invariant (P := Guard) (by decide)
    (fun _ _ _ h s d e R owner ok live =>
      h s d e R owner ok.prefix (fun l => live (leakLater l)))
    guardClosed ?fresh ?protocol
  case fresh =>
    intro seq S S' k _ _ s d e R _ _ _
    exact ⟨fun _ _ _ => rfl,fun _ => ⟨rfl,rfl,rfl,rfl⟩⟩
  case protocol =>
    intro seq S g S' prior ih hs hg m hm s d e R owner ok live
    refine ⟨safeOut (Ghash.network prior) hs hg m hm s d e live,?_⟩
    simp only [rules,isGroundInstance_cons,isGroundInstance_nil,or_false] at hg
    rcases hg with ⟨θ,sorted,rfl⟩ | ⟨θ,-,rfl⟩ | ⟨θ,-,rfl⟩ | ⟨θ,-,rfl⟩ | ⟨θ,-,rfl⟩ | ⟨θ,-,rfl⟩ | ⟨θ,-,rfl⟩ | ⟨_,-,rfl⟩ | ⟨θ,-,rfl⟩ | ⟨θ,-,rfl⟩
    all_goals try solve | simp [Rule.inst,Fact.inst,Advance.deep,RevealRead.deep,Repeat.deep] at hm
    · simp [Rule.inst,Fact.inst,Connect.deep,Term.inst_var] at hm
      obtain ⟨k,hk⟩ := sorted ⟨"cid",.fresh⟩
      rw [hm,hk]
      exact fun _ => ⟨rfl,rfl,rfl,rfl⟩
    · let msgθ := fun a => Msg.cls E (θ ⟨a,.msg⟩)
      let o := msgθ "x"
      let n := msgθ "n"
      let v := nonce o n
      let a := msgθ "a"
      let plain := payload o n
      let c := fieldXor plain (pad (key o) v)
      have row : o = R.owner → R.row v = (a,c,true) := by
        intro same
        apply ok.1
        rw [← same]
        refine ⟨seq.length,Send.deep.inst E θ,S',msgθ "s",msgθ "d",n,plain,by simp [E],false,?_⟩
        simp only [Rule.inst,Fact.inst,Send.deep,Term.inst_var,Term.inst_app,List.map,Msg.cls_app]
        rfl
      simp [Rule.inst,Fact.inst,Send.deep,Term.inst_var,Term.inst_app,Msg.cls_app] at hm
      rcases hm with rfl | rfl | rfl
      · unfold Safe
        rw [view_app]
        exact fun _ => ⟨rfl,rfl,rfl,rfl⟩
      · exact safeText (o := o) (n := n) row
      · change Safe R (serial (key o) v a c)
        rw [← calculation,tagSafe]
        intro _ same
        rw [row same]
        exact ⟨rfl,rfl⟩
    · let msgθ := fun a => Msg.cls E (θ ⟨a,.msg⟩)
      let o := msgθ "x"
      let n := msgθ "n"
      let v := nonce o n
      let a := msgθ "a"
      let plain := msgθ "m"
      let c := fieldXor plain (pad (key o) v)
      have row : o = R.owner → R.row v = (a,c,false) := by
        intro same
        apply ok.1
        rw [← same]
        refine ⟨seq.length,Choose.deep.inst E θ,S',msgθ "s",msgθ "d",n,plain,by simp [E],false,?_⟩
        simp only [Rule.inst,Fact.inst,Choose.deep,Term.inst_var,Term.inst_app,List.map,Msg.cls_app]
        rfl
      simp [Rule.inst,Fact.inst,Choose.deep,Term.inst_var,Term.inst_app,Msg.cls_app] at hm
      rcases hm with rfl | rfl | rfl
      · unfold Safe
        rw [view_app]
        exact fun _ => ⟨rfl,rfl,rfl,rfl⟩
      · apply safeChosen (o := o) row
        exact (ih plain (.inr (.inr (hs.premise_mem (by
          simp [Rule.inst,Fact.inst,Choose.deep,Term.inst_var,plain,msgθ,E]))))
          s d e R owner ok.prefix (fun h => live (leakLater h))).2
      · change Safe R (serial (key o) v a c)
        rw [← calculation,tagSafe]
        intro _ same
        rw [row same]
        exact ⟨rfl,rfl⟩
    · let msgθ := fun a => Msg.cls E (θ ⟨a,.msg⟩)
      let o := msgθ "x"
      let n := msgθ "n"
      let v := nonce o n
      let a := msgθ "a"
      let c := msgθ "c"
      let plain := fieldXor c (pad (key o) v)
      have row : o = R.owner → R.row v = (a,c,false) := by
        intro same
        apply ok.1
        rw [← same]
        refine ⟨seq.length,Tag.deep.inst E θ,S',msgθ "s",msgθ "d",n,plain,by simp [E],true,?_⟩
        simp only [Rule.inst,Fact.inst,Tag.deep,Term.inst_var,Term.inst_app,List.map,Msg.cls_app]
        rfl
      simp [Rule.inst,Fact.inst,Tag.deep,Term.inst_var,Term.inst_app,Msg.cls_app] at hm
      rcases hm with rfl | rfl
      · unfold Safe
        rw [view_app]
        exact fun _ => ⟨rfl,rfl,rfl,rfl⟩
      · change Safe R (serial (key o) v a c)
        rw [← calculation,tagSafe]
        intro _ same
        rw [row same]
        exact ⟨rfl,rfl⟩
    · simp [Rule.inst,Fact.inst,Receive.deep] at hm
    · simp [Rule.inst,Fact.inst,Rotate.deep] at hm
    · simp [Rule.inst,Fact.inst,Reveal.deep,Term.inst_var] at hm
      subst m
      let t := Msg.cls E (θ ⟨"s",.msg⟩)
      let b := Msg.cls E (θ ⟨"d",.msg⟩)
      let o := Msg.cls E (θ ⟨"x",.msg⟩)
      let n := Msg.cls E (θ ⟨"n",.msg⟩)
      obtain ⟨p,j,_,held,_⟩ := cursors t b prior
      obtain ⟨_,state,_,_⟩ := held o n (hs.premise_mem (List.Mem.head _))
      change Safe R o
      rw [state]
      cases p with
      | zero => rw [secret,start,Safe,view_app]; exact fun _ => ⟨rfl,rfl,rfl,rfl⟩
      | succ _ => rw [secret,advance,Safe,view_app]; exact fun _ => ⟨rfl,rfl,rfl,rfl⟩
    · simp [Rule.inst,Fact.inst,RevealRead.deep,Term.inst_var] at hm
      subst m
      let t := Msg.cls E (θ ⟨"s",.msg⟩)
      let b := Msg.cls E (θ ⟨"d",.msg⟩)
      let o := Msg.cls E (θ ⟨"x",.msg⟩)
      obtain ⟨p,_,_,_,held,_⟩ := readPosition t b prior
      obtain ⟨_,state,_,_⟩ := held o (Msg.cls E (θ ⟨"n",.msg⟩)) (hs.premise_mem (List.Mem.head _))
      change Safe R o
      rw [state]
      cases p with
      | zero => rw [secret,start,Safe,view_app]; exact fun _ => ⟨rfl,rfl,rfl,rfl⟩
      | succ _ => rw [secret,advance,Safe,view_app]; exact fun _ => ⟨rfl,rfl,rfl,rfl⟩
    -- A tag at a reused nonce is safe for another key by the key bit, and for
    -- this key because the step itself sets the loose flag through Fits.
    · let msgθ := fun a => Msg.cls E (θ ⟨a,.msg⟩)
      let o := msgθ "x"
      let v := nonce o (msgθ "n")
      have slack : o = R.owner → R.loose = true := by
        intro same
        cases tight : R.loose with
        | true => rfl
        | false =>
          refine absurd ?_ (ok.2 tight seq.length (Repeat.deep.inst E θ) S' (by simp [E])
            (msgθ "s") (msgθ "d"))
          rw [← same]
          simp only [Rule.inst,Fact.inst,Repeat.deep,Term.inst_var,Term.inst_app,List.map,
            Msg.cls_app,repeated,o,msgθ]
          exact .tail _ (List.Mem.head _)
      simp [Rule.inst,Fact.inst,Repeat.deep,Term.inst_var,Term.inst_app,Msg.cls_app] at hm
      rcases hm with rfl | rfl
      · unfold Safe
        rw [view_app]
        exact fun _ => ⟨rfl,rfl,rfl,rfl⟩
      · change Safe R (serial (key o) v (msgθ "a") (msgθ "c"))
        rw [← calculation,tagSafe]
        intro tight same
        rw [slack same] at tight
        exact absurd tight (by decide)

#print axioms respects
#print axioms network
end Record

theorem protectedStep (hs : Fire S g U) {k j v m : M} (ha : (⟨"Protected",false,[s,d,k,j,v,m]⟩ : F) ∈ g.actions) :
    ∃ a, slot s d a j ∈ g.premises ∧ slot s d a (inc j) ∈ g.conclusions ∧
      k = key a ∧ v = nonce a j ∧ m = payload a j := by
  have hg := Theory.isGroundInstance_of_action hs ha (by simp)
  simp only [rules,isGroundInstance_cons,isGroundInstance_nil,or_false] at hg
  rcases hg with ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨_,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩
  all_goals try solve | simp [Rule.inst,Fact.inst,Advance.deep,RevealRead.deep,Repeat.deep] at ha
  · simp [Rule.inst,Fact.inst,Connect.deep] at ha
  · simp [Rule.inst,Fact.inst,Send.deep,Term.inst_app,Term.inst_var,Msg.cls_app] at ha
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := ha
    simp only [Rule.inst,Fact.inst,Send.deep,Term.inst_app,Term.inst_var,Msg.cls_app,List.map]
    exact ⟨_,List.Mem.head _,List.Mem.head _,rfl,rfl,rfl⟩
  · simp [Rule.inst,Fact.inst,Choose.deep] at ha
  · simp [Rule.inst,Fact.inst,Tag.deep] at ha
  · simp [Rule.inst,Fact.inst,Receive.deep] at ha
  · simp [Rule.inst,Fact.inst,Rotate.deep] at ha
  · simp [Rule.inst,Fact.inst,Reveal.deep] at ha

theorem privateKnowledge {j : Nat} {m : M} {e : Nat} (hr : Reach seq S)
    (hj : seq[j]? = some (g,U)) (known : (⟨"K",false,[m]⟩ : F) ∈ g.actions)
    (hm : m = payload (secret s d e) n) : Leaked (seq.take j) s d e := by
  obtain ⟨prior,stepNow,_⟩ := hr.step_at hj
  have observed := Theory.known_of_action (by decide) stepNow known
  apply Classical.byContradiction
  intro absent
  obtain ⟨R,fits,owner,_,_⟩ := Record.hasTable prior (secret s d e) nilblock true (by simp)
  have clean := ((Record.network prior m (.inl observed) s d e R owner fits absent).2 []).1
  rw [hm,Record.viewPlain,← owner,Record.ownMark] at clean
  contradiction

theorem Timely.direction {k : M} {j : Nat} (h : Timely seq s d k j) :
    ∃ y : Raw, InDomain deep.sig .msg y ∧ ∃ q : Rat, q < (j : Rat)+1 ∧
      (Event seq (exposed s d (Msg.cls E y)) q ∨ Event seq (readExposed s d (Msg.cls E y)) q) := by
  obtain ⟨y,b,q,lt,whereFrom⟩ := h
  exact ⟨y,b,q,lt,whereFrom.imp And.left And.left⟩

theorem protects : recordSecrecy := by
  rw [recordSecrecy,holds_allTraces_iff _ _ _ _ rfl]
  intro seq S hr _ θ _
  simp only [recordSecrecy.deep]
  tamarin_sat
  rintro s _ d _ k _ n _ v _ m _ qi qj ⟨⟨i,g,U,rfl,hi,wi⟩,known⟩
  obtain ⟨prior,stepNow,_⟩ := hr.step_at hi
  obtain ⟨y,prem,_,hy,_,hm⟩ := protectedStep stepNow wi
  obtain ⟨e,r,_,held,_⟩ := cursors (Msg.cls E s) (Msg.cls E d) prior
  obtain ⟨_,he,_,_⟩ := held _ _ (stepNow.premise_mem prem)
  rw [he] at hy hm
  rcases known with ⟨j,h,V,rfl,hj,act⟩ | ⟨j,h,V,rfl,hj,act⟩
  · have lost := privateKnowledge hr hj act hm
    exact (keyLeak hr lost hy).direction
  · have lost := markKnowledge hr hj act (s := Msg.cls E s) (d := Msg.cls E d) (e := e)
      (by rw [hy,viewKey]; exact (viewSecret _ _ _ _ _ _ _).mpr ⟨rfl,rfl,rfl⟩)
    exact (keyLeak hr lost hy).direction

#print axioms protects

theorem privacy : forwardSecrecy := by
  rw [forwardSecrecy,holds_allTraces_iff _ _ _ _ rfl]
  intro seq S hr _ θ _
  simp only [forwardSecrecy.deep]
  tamarin_sat
  rintro s _ d _ x _ k _ n _ v _ m _ qi qj qt
    ⟨⟨i,g,U,rfl,hi,wi⟩,_,⟨j,l,W,rfl,hj,hk⟩⟩
  obtain ⟨prior,stepNow,_⟩ := hr.step_at hi
  obtain ⟨y,prem,_,hy,_,hm⟩ := protectedStep stepNow wi
  obtain ⟨p,r,_,held,_⟩ := cursors (Msg.cls E s) (Msg.cls E d) prior
  obtain ⟨_,hp,_,_⟩ := held _ _ (stepNow.premise_mem prem)
  rw [hp] at hy hm
  exact keyLeak hr (privateKnowledge hr hj hk hm) hy

#print axioms privacy


namespace Record

-- The table is defined for any nonce. For a nonce that never occurred,
-- choose a default header distinct from the one in the observed tag.
theorem knownTag {s d v a c : M} {e : Nat} (hr : Reach seq S)
    (calm : Quiet seq (secret s d e))
    (known : Known S (batched (key (secret s d e)) v a c)) :
    (∃ b, Issued seq (key (secret s d e)) v a c b) ∨ Leaked seq s d e := by
  by_cases leak : Leaked seq s d e
  · exact .inr leak
  left
  obtain ⟨other,diff⟩ : ∃ other : M, other ≠ a := by
    by_cases h : client = a
    · exact ⟨server,h ▸ Ne.symm directions⟩
    · exact ⟨client,h⟩
  obtain ⟨R,fits,owner,tight,fallback⟩ := hasTable hr (secret s d e) other false (fun _ => calm)
  have fields := (tagSafe R (secret s d e) v a c).mp
    (network hr _ known s d e R owner fits leak).2 tight owner.symm
  rcases fallback v with missing | ⟨a',c',b,row⟩
  · exact (diff (missing.symm.trans fields.1)).elim
  have eq := fits.1 v a' c' b (by rw [owner]; exact row)
  rw [eq] at fields
  obtain ⟨rfl,rfl⟩ : a' = a ∧ c' = c := fields
  exact ⟨b,row⟩

-- Select a matching write using the tag and the key. This argument
-- works before any receive, without a corresponding sender premise.
theorem authenticate {s d k v a c : M} {e j : Nat} {V : St}
    (hr : Reach seq S) (prior : Reach (seq.take j) V)
    (calm : Quiet (seq.take j) (secret s d e))
    (selected : k = key (secret s d e))
    (known : Known V (batched k v a c)) :
    (∃ (i : Nat) (g : G) (U : St) (m : M) (b : Nat), seq[i]? = some (g,U) ∧ i < j ∧
      v = nonce (secret s d e) (counter b) ∧ wrote s d k (counter b) v m ∈ g.actions ∧
      sent s d k (counter b) v a m c (batched k v a c) ∈ g.actions) ∨
      Timely seq s d k j := by
  rw [selected] at known
  rcases knownTag prior calm known with found | lost
  · left
    obtain ⟨b,i,u,W,t,f,p,w,hi,tag,rows⟩ := found
    rw [List.getElem?_take] at hi
    split at hi
    case isFalse => contradiction
    rename_i lt
    rw [← selected] at rows
    have issued : wrote t f k p v w ∈ u.actions := by rw [rows]; exact List.Mem.head _
    obtain ⟨earlier,stepSend,_⟩ := hr.step_at hi
    obtain ⟨y,prem,_,hy,hv⟩ := writeStep stepSend issued
    obtain ⟨q,r,_,held,_⟩ := cursors t f earlier
    obtain ⟨_,he,hp,_⟩ := held _ _ (stepSend.premise_mem prem)
    rw [he] at hy hv
    obtain ⟨rfl,rfl,rfl⟩ := sameKey (hy.symm.trans selected)
    subst p
    refine ⟨i,u,W,w,r,hi,lt,hv,issued,?_⟩
    rw [rows,calculation]
    exact .tail _ (.head _)
  · exact .inr (keyLeak hr lost selected)

#print axioms knownTag
#print axioms authenticate

end Record

theorem writtenFields {k v m : M} (hs : Fire S g U) (ha : wrote s d k n v m ∈ g.actions) :
    ∃ r z : Raw, r.Built deep.sig ∧ z.Built deep.sig ∧ n = Msg.cls E r ∧ m = Msg.cls E z := by
  have source := Theory.isGroundInstance_of_action hs ha (by simp [wrote])
  simp only [rules,isGroundInstance_cons,isGroundInstance_nil,or_false] at source
  rcases source with ⟨σ,-,rfl⟩ | ⟨σ,sorted,rfl⟩ | ⟨σ,sorted,rfl⟩ | ⟨σ,sorted,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨_,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩
  all_goals try solve | simp [Rule.inst,Fact.inst,Advance.deep,RevealRead.deep,Repeat.deep,wrote] at ha
  all_goals simp [Rule.inst,Fact.inst,Connect.deep,Send.deep,Choose.deep,Tag.deep,Receive.deep,
    Rotate.deep,Reveal.deep,Term.inst_app,Term.inst_var,wrote] at ha
  · refine ⟨_,_,sorted ⟨"n",.msg⟩,?_,ha.2.2.2.1,ha.2.2.2.2.2⟩
    refine Msg.Built.app _ _ (by change deep.sig.hasSym "privateBlock" 2 = true; decide) ?_
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl
    · exact sorted ⟨"x",.msg⟩
    · exact sorted ⟨"n",.msg⟩
  · exact ⟨_,_,sorted ⟨"n",.msg⟩,sorted ⟨"m",.msg⟩,ha.2.2.2.1,ha.2.2.2.2.2⟩

  · refine ⟨_,_,sorted ⟨"n",.msg⟩,?_,ha.2.2.2.1,ha.2.2.2.2.2⟩
    repeat' first
      | exact sorted ⟨"n",.msg⟩
      | exact sorted ⟨"x",.msg⟩
      | exact sorted ⟨"c",.msg⟩
      | (refine Msg.Built.app _ _ (by rfl) ?_
         intro z hz
         simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
         first | (rcases hz with rfl | rfl) | subst z)

/-- Only the reusing sender marks a nonce reuse, and it names two messages
    of the signature. The exception in the origin lemmas quantifies over them. -/
theorem repeatedFields {t b k : M} (hs : Fire S g U) (ha : repeated t b k ∈ g.actions) :
    ∃ p q : Raw, p.Built deep.sig ∧ q.Built deep.sig ∧ t = Msg.cls E p ∧ b = Msg.cls E q := by
  have source := Theory.isGroundInstance_of_action hs ha (by simp [repeated])
  simp only [rules,isGroundInstance_cons,isGroundInstance_nil,or_false] at source
  rcases source with ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨_,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,sorted,rfl⟩
  all_goals try solve | simp [Rule.inst,Fact.inst,Connect.deep,Send.deep,Choose.deep,Tag.deep,
    Receive.deep,Rotate.deep,Reveal.deep,Advance.deep,RevealRead.deep,repeated] at ha
  simp [Rule.inst,Fact.inst,Repeat.deep,Term.inst_app,Term.inst_var,Msg.cls_app,repeated] at ha
  exact ⟨_,_,sorted ⟨"s",.msg⟩,sorted ⟨"d",.msg⟩,ha.1,ha.2.1⟩

theorem validTag : tagOrigin := by
  rw [tagOrigin,holds_allTraces_iff _ _ _ _ rfl]
  intro seq S hr _ θ _
  simp only [tagOrigin.deep]
  tamarin_sat
  rintro s _ d _ k _ a _ c _ w _ qi qj
    ⟨⟨i,g,U,rfl,hi,wi⟩,⟨j,h,V,rfl,hj,act⟩⟩
  obtain ⟨prior,stepNow,_⟩ := hr.step_at hj
  have known := Theory.known_of_action (by decide) stepNow act
  simp only [Msg.cls_app,List.map] at known
  have input : Known _ (batched (Msg.cls E k) (Msg.cls E w) (Msg.cls E a) (Msg.cls E c)) :=
    .inl known
  obtain ⟨e,selected⟩ := installationInfo hr hi wi
  by_cases calm : Quiet (seq.take j) (secret (Msg.cls E s) (Msg.cls E d) e)
  · rcases Record.authenticate hr prior calm selected input with
      ⟨l,u,W,x,r,hl,lt,_,other,auth⟩ | lost
    · obtain ⟨p,z,bp,bz,eq,rfl⟩ := writtenFields (hr.step_at hl).2.1 other
      refine .inl ⟨p,bp,z,bz,(l : Rat)+1,⟨l,u,W,rfl,hl,?_⟩,stepTime_lt.mpr lt⟩
      rw [eq] at auth
      simp only [Msg.cls_app,List.map]
      exact auth
    · exact .inr (.inr lost)
  · obtain ⟨l,u,W,t0,b0,hl,mem⟩ := Quiet.witness calm
    rw [List.getElem?_take] at hl
    split at hl
    case isFalse => contradiction
    rename_i lt
    obtain ⟨p,q,bp,bq,rfl,rfl⟩ := repeatedFields (hr.step_at hl).2.1 mem
    refine .inr (.inl ⟨p,bp,q,bq,(l : Rat)+1,⟨l,u,W,rfl,hl,?_⟩,stepTime_lt.mpr lt⟩)
    simp only [selected]
    exact mem

def ku := Msg.cls E (.pub (PubConst.const "key_update") : Raw)
def ready (s d x n m : M) : F := ⟨"Ready",false,[s,d,x,n,m]⟩
def checked (s d x n v a c t : M) : F := ⟨"Checked",false,[s,d,x,n,v,a,c,t]⟩
def advanced (s d x y : M) : F := ⟨"Advanced",false,[s,d,x,y]⟩

theorem sentBeforeErasure : sentUpdate := by
  rw [sentUpdate,holds_allTraces_iff _ _ _ _ rfl]
  intro seq S hr _ θ _
  simp only [sentUpdate.deep]
  tamarin_sat
  rintro s _ d _ x _ k _ qi ⟨i,g,U,rfl,hi,ai⟩
  have source := Theory.isGroundInstance_of_action (hr.step_at hi).2.1 ai (by simp)
  simp only [rules,isGroundInstance_cons,isGroundInstance_nil,or_false] at source
  rcases source with ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩
  all_goals try solve
    | simp [Rule.inst,Fact.inst,Connect.deep,Send.deep,Choose.deep,Tag.deep,Receive.deep,Reveal.deep,Advance.deep,RevealRead.deep,Repeat.deep] at ai
  simp [Rule.inst,Fact.inst,Rotate.deep,Term.inst_app,Term.inst_var,Msg.cls_app] at ai
  have prev : ready (Msg.cls E s) (Msg.cls E d) (Msg.cls E x) (Msg.cls E (σ ⟨"n",.msg⟩)) ku ∈
      (Rule.inst E σ Rotate.deep).premises := by
    simp [Rule.inst,Fact.inst,Rotate.deep,Term.inst_var,Term.inst_pub,ku,ready,ai]
  obtain ⟨j,h,V,lt,hj,mark⟩ := hr.premise_produced hi prev
  have issuer := Theory.isGroundInstance_of_conclusion (hr.step_at hj).2.1 mark
    (by simp [ready]) (by simp [ready]) (by simp [ready])
  simp only [rules,isGroundInstance_cons,isGroundInstance_nil,or_false] at issuer
  rcases issuer with ⟨τ,-,rfl⟩ | ⟨τ,-,rfl⟩ | ⟨τ,sorted,rfl⟩ | ⟨τ,-,rfl⟩ | ⟨τ,-,rfl⟩ | ⟨τ,-,rfl⟩ | ⟨τ,-,rfl⟩ | ⟨τ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩
  all_goals try solve
    | simp [Rule.inst,Fact.inst,Connect.deep,Send.deep,Tag.deep,Receive.deep,Rotate.deep,Reveal.deep,Advance.deep,RevealRead.deep,Repeat.deep,ready] at mark
  simp [Rule.inst,Fact.inst,Choose.deep,Term.inst_app,Term.inst_var,Msg.cls_app,ready] at mark
  refine ⟨τ ⟨"n",.msg⟩,sorted ⟨"n",.msg⟩,(j : Rat)+1,⟨j,_,V,rfl,hj,?_⟩,stepTime_lt.mpr lt⟩
  have points : Msg.cls E k = key (Msg.cls E x) := by rw [ai.2.2.2,ai.2.2.1]; rfl
  simp [Rule.inst,Fact.inst,Choose.deep,Term.inst_var,Term.inst_app,Msg.cls_app,
    points,mark,key]
  exact mark.2.2.2.2

-- The only transition installing a new receive key consumes a checked record
-- under the old key. No condition on the time of a reveal is needed.
theorem checkedSource (hs : Fire S g U) {r w a c t : M}
    (issued : checked s d x r w a c t ∈ g.conclusions) :
    accepted s d (key x) r w a (fieldXor c (pad (key x) w)) c t ∈ g.actions := by
  have source := Theory.isGroundInstance_of_conclusion hs issued
    (by simp [checked]) (by simp [checked]) (by simp [checked])
  simp only [rules,isGroundInstance_cons,isGroundInstance_nil,or_false] at source
  rcases source with ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩
  all_goals simp [Rule.inst,Fact.inst,Connect.deep,Send.deep,Choose.deep,Tag.deep,Receive.deep,Rotate.deep,Reveal.deep,Advance.deep,RevealRead.deep,Repeat.deep,Term.inst_var,Term.inst_app,Msg.cls_app,checked] at issued
  simp [Rule.inst,Fact.inst,Receive.deep,Term.inst_var,Term.inst_app,Msg.cls_app,accepted,
    issued,key,fieldXor,pad]

#print axioms sentBeforeErasure
#print axioms checkedSource


-- Passing through a record reception preserves the current read secret.
-- Follow it back to the handshake or to the preceding advancement.
def PriorUpdate (seq : History) (s d x : M) (i : Nat) : Prop :=
  ∃ (y r w a t : Raw), y.Built deep.sig ∧ r.Built deep.sig ∧ w.Built deep.sig ∧
    a.Built deep.sig ∧ t.Built deep.sig ∧ x = advance (Msg.cls E y) ∧
    ∃ (j l : Nat) (h f : G) (V W : St), seq[j]? = some (h,V) ∧ seq[l]? = some (f,W) ∧
      accepted s d (key (Msg.cls E y)) (Msg.cls E r) (Msg.cls E w) (Msg.cls E a)
        ku (fieldXor ku (pad (key (Msg.cls E y)) (Msg.cls E w))) (Msg.cls E t) ∈ h.actions ∧
      advanced s d (Msg.cls E y) x ∈ f.actions ∧ j < l ∧ l < i

theorem readOrigin {i : Nat} (hr : Reach seq S) (hi : seq[i]? = some (g,U))
    (current : reader s d x n ∈ g.premises) :
    x = start s d ∨ PriorUpdate seq s d x i := by
  induction i using Nat.strongRecOn generalizing g U n with
  | ind i ih =>
    obtain ⟨l,f,W,lt,hl,out⟩ := hr.premise_produced hi current
    have hg := Theory.isGroundInstance_of_conclusion (hr.step_at hl).2.1 out
      (by simp [reader]) (by simp [reader]) (by simp [reader])
    simp only [rules,isGroundInstance_cons,isGroundInstance_nil,or_false] at hg
    rcases hg with ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,sorted,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩
    all_goals simp [Rule.inst,Fact.inst,Connect.deep,Send.deep,Choose.deep,Tag.deep,Receive.deep,Rotate.deep,Reveal.deep,Advance.deep,RevealRead.deep,Repeat.deep,Term.inst_app,Term.inst_var,Msg.cls_app,reader] at out
    · rcases out with ⟨rfl,rfl,rfl,_⟩ | ⟨rfl,rfl,rfl,_⟩ <;> exact .inl rfl
    · have input : reader s d x (Msg.cls E (σ ⟨"n",.msg⟩)) ∈ (Rule.inst E σ Receive.deep).premises :=
        by simp [Rule.inst,Fact.inst,Receive.deep,Term.inst_var,reader,out]
      rcases ih l lt hl input with base | past
      · exact .inl base
      obtain ⟨y,r,w,a,t,hy,hr',hw,ha,ht,eq,j,k,p,q,V,Z,hj,hk,accepted',adv,jk,kl⟩ := past
      exact .inr ⟨y,r,w,a,t,hy,hr',hw,ha,ht,eq,j,k,p,q,V,Z,hj,hk,accepted',adv,jk,Nat.lt_trans kl lt⟩
    · let term := fun v => σ ⟨v,.msg⟩
      let val := fun v => Msg.cls E (term v)
      have ack : checked s d (val "x") (val "n") (val "v") (val "a")
          (fieldXor ku (pad (key (val "x")) (val "v"))) (val "t") ∈ (Rule.inst E σ Advance.deep).premises := by
        simp [Rule.inst,Fact.inst,Advance.deep,Term.inst_var,Term.inst_app,Term.inst_pub,
          Msg.cls_app,checked,fieldXor,ku,pad,key,term,val,out]
      obtain ⟨j,h,V,jl,hj,mark⟩ := hr.premise_produced hl ack
      have receipt := checkedSource (hr.step_at hj).2.1 mark
      rw [unpad] at receipt
      refine .inr ⟨term "x",term "n",term "v",term "a",term "t",
        sorted ⟨"x",.msg⟩,sorted ⟨"n",.msg⟩,sorted ⟨"v",.msg⟩,sorted ⟨"a",.msg⟩,sorted ⟨"t",.msg⟩,
        out.2.2.1,j,l,h,_,V,W,hj,hl,receipt,?_,jl,lt⟩
      simp [Rule.inst,Fact.inst,Advance.deep,Term.inst_var,Term.inst_app,Msg.cls_app,advanced,out,term]
    · have input : reader s d x n ∈ (Rule.inst E σ RevealRead.deep).premises :=
        by simp [Rule.inst,Fact.inst,RevealRead.deep,Term.inst_var,reader,out]
      rcases ih l lt hl input with base | past
      · exact .inl base
      obtain ⟨y,r,w,a,t,hy,hr',hw,ha,ht,eq,j,k,p,q,V,Z,hj,hk,accepted',adv,jk,kl⟩ := past
      exact .inr ⟨y,r,w,a,t,hy,hr',hw,ha,ht,eq,j,k,p,q,V,Z,hj,hk,accepted',adv,jk,Nat.lt_trans kl lt⟩

theorem orderedUpdate : updateOrder := by
  rw [updateOrder,holds_allTraces_iff _ _ _ _ rfl]
  intro seq S hr _ θ _
  simp only [updateOrder.deep]
  tamarin_sat
  rintro s _ d _ k _ n _ v _ a _ m _ c _ t _ qi ⟨i,g,U,rfl,hi,ai⟩
  obtain ⟨x,hk,reads,_⟩ := readsWith (hr.step_at hi).2.1 ai
  rcases readOrigin hr hi reads with base | advancedOnce
  · left
    rw [← Msg.cls_eq_iff]
    simp only [Msg.cls_app,List.map,hk,base]
    rfl
  obtain ⟨y,r,w,b,u,hy,hr',hw,hb,hu,hx,j,l,h,f,V,W,hj,hl,record,adv,jl,li⟩ := advancedOnce
  refine .inr ⟨y,hy,r,hr',w,hw,b,hb,u,hu,(j : Rat)+1,(l : Rat)+1,
    ⟨j,h,V,rfl,hj,?_⟩,⟨l,f,W,rfl,hl,?_⟩,stepTime_lt.mpr jl,stepTime_lt.mpr li,?_⟩
  · simp only [Msg.cls_app,List.map]
    exact record
  · rw [hx] at adv
    simp only [Msg.cls_app,List.map]
    exact adv
  · rw [← Msg.cls_eq_iff]
    simp only [Msg.cls_app,List.map,hk,hx]
    rfl

#print axioms readOrigin
#print axioms orderedUpdate

-- A nonzero receive counter comes from the preceding Receive. A
-- RevealRead between the two receipts preserves the counter unchanged.
theorem previousRecord {i : Nat} (hr : Reach seq S) (hi : seq[i]? = some (g,U))
    (current : reader s d x (inc n) ∈ g.premises) :
    ∃ (w b p z u : Raw), w.Built deep.sig ∧ b.Built deep.sig ∧ p.Built deep.sig ∧
      z.Built deep.sig ∧ u.Built deep.sig ∧ ∃ (j : Nat) (h : G) (V : St),
      seq[j]? = some (h,V) ∧ j < i ∧
      accepted s d (key x) n (Msg.cls E w) (Msg.cls E b) (Msg.cls E p) (Msg.cls E z)
        (Msg.cls E u) ∈ h.actions := by
  induction i using Nat.strongRecOn generalizing g U with
  | ind i ih =>
    obtain ⟨l,f,W,lt,hl,out⟩ := hr.premise_produced hi current
    have hg := Theory.isGroundInstance_of_conclusion (hr.step_at hl).2.1 out
      (by simp [reader]) (by simp [reader]) (by simp [reader])
    simp only [rules,isGroundInstance_cons,isGroundInstance_nil,or_false] at hg
    rcases hg with ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,sorted,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩
    all_goals simp [Rule.inst,Fact.inst,Connect.deep,Send.deep,Choose.deep,Tag.deep,Receive.deep,Rotate.deep,Reveal.deep,Advance.deep,RevealRead.deep,Repeat.deep,Term.inst_app,Term.inst_var,Msg.cls_app,reader] at out
    · rcases out with ⟨_,_,_,eq⟩ | ⟨_,_,_,eq⟩ <;> exact (notFirst n eq).elim
    · obtain ⟨rfl,rfl,rfl,eq⟩ := out
      obtain rfl := predecessor (m := Msg.cls E (σ ⟨"n",.msg⟩)) eq
      let arg := fun i : Fin 9 => (Receive.deep.actions[0]'(by decide)).args[i.val]'i.isLt
      have built (i : Fin 9) : ((arg i).inst σ).Built deep.sig :=
        Term.inst_built (by intro h; contradiction) sorted _
          ((by decide : ∀ i : Fin 9, (arg i).declared deep.sig = true) i)
      refine ⟨_,_,_,_,_,built 4,built 5,built 6,built 7,built 8,l,_,W,hl,lt,?_⟩
      have keyArg : key (Msg.cls E (σ ⟨"x",.msg⟩)) = Msg.cls E ((arg 2).inst σ) := by
        change _ = Msg.cls E (.app "writeKey" [σ ⟨"x",.msg⟩])
        rw [Msg.cls_app]
        rfl
      rw [keyArg]
      exact .head _
    · exact (notFirst n out.2.2.2).elim
    · have input : reader s d x (inc n) ∈ (Rule.inst E σ RevealRead.deep).premises :=
        by simp [Rule.inst,Fact.inst,RevealRead.deep,Term.inst_var,reader,out]
      obtain ⟨w,b,p,z,u,hw,hb,hp,hz,hu,j,h,V,hj,jl,accepted'⟩ := ih l lt hl input
      exact ⟨w,b,p,z,u,hw,hb,hp,hz,hu,j,h,V,hj,Nat.lt_trans jl lt,accepted'⟩

theorem inOrder : recordOrder := by
  rw [recordOrder,holds_allTraces_iff _ _ _ _ rfl]
  intro seq S hr _ θ _
  simp only [recordOrder.deep]
  tamarin_sat
  rintro s _ d _ k _ n _ v _ a _ m _ c _ t _ qi ⟨i,g,U,rfl,hi,ai⟩
  simp only [Msg.cls_app,List.map] at ai
  obtain ⟨x,hk,reads,_⟩ := readsWith (hr.step_at hi).2.1 ai
  obtain ⟨w,b,p,z,u,hw,hb,hp,hz,hu,j,h,V,hj,lt,act⟩ :=
    previousRecord (n := Msg.cls E n) hr hi reads
  refine ⟨w,hw,b,hb,p,hp,z,hz,u,hu,(j : Rat)+1,⟨j,h,V,rfl,hj,?_⟩,stepTime_lt.mpr lt⟩
  rw [← hk] at act
  exact act

#print axioms inOrder

theorem acceptance {k v a m c t : M} (hs : Fire S g U)
    (action : accepted s d k n v a m c t ∈ g.actions) :
    (⟨"In",false,[batched k v a c]⟩ : F) ∈ g.premises ∧
    m = fieldXor c (pad k v) ∧ t = batched k v a c := by
  have source := Theory.isGroundInstance_of_action hs action (by simp [accepted])
  simp only [rules,isGroundInstance_cons,isGroundInstance_nil,or_false] at source
  rcases source with ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨_,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩
  all_goals try solve | simp [Rule.inst,Fact.inst,Advance.deep,RevealRead.deep,Repeat.deep,accepted] at action
  all_goals simp [Rule.inst,Fact.inst,Connect.deep,Send.deep,Choose.deep,Tag.deep,Receive.deep,
    Rotate.deep,Reveal.deep,Term.inst_app,Term.inst_var,Msg.cls_app,accepted] at action
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := action
  simp [Rule.inst,Fact.inst,Receive.deep,Term.inst_app,Term.inst_var,Msg.cls_app,
    pad,batched,fieldXor,mul,mult,toField,lengths]

theorem encrypted {k v a m c t : M} (hs : Fire S g U)
    (action : Record.sent s d k n v a m c t ∈ g.actions) : c = fieldXor m (pad k v) := by
  have source := Theory.isGroundInstance_of_action hs action (by simp [Record.sent])
  simp only [rules,isGroundInstance_cons,isGroundInstance_nil,or_false] at source
  rcases source with ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨_,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩
  all_goals try solve | simp [Rule.inst,Fact.inst,Advance.deep,RevealRead.deep,Repeat.deep,Record.sent] at action
  all_goals simp [Rule.inst,Fact.inst,Connect.deep,Send.deep,Choose.deep,Tag.deep,Receive.deep,
    Rotate.deep,Reveal.deep,Repeat.deep,Term.inst_app,Term.inst_var,Msg.cls_app,Record.sent] at action
  all_goals
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := action
    first | rfl | exact (unpad _ _).symm

theorem integrity : origin := by
  rw [origin,holds_allTraces_iff _ _ _ _ rfl]
  intro seq S hr _ θ _
  simp only [origin.deep]
  tamarin_sat
  rintro s _ d _ k _ n _ v _ a _ m _ c _ t _ qi ⟨i,g,U,rfl,hi,ai⟩
  obtain ⟨prior,stepNow,_⟩ := hr.step_at hi
  obtain ⟨tag,mp,tp⟩ := acceptance stepNow ai
  obtain ⟨x,hk,reads,_,hv⟩ := readsWith stepNow ai
  obtain ⟨e,b,_,_,held,_⟩ := readPosition (Msg.cls E s) (Msg.cls E d) prior
  obtain ⟨_,hx,hn,_⟩ := held _ _ (stepNow.premise_mem reads)
  rw [hx] at hk hv
  rw [hn] at hv
  by_cases calm : Quiet (seq.take i) (secret (Msg.cls E s) (Msg.cls E d) e)
  · rcases Record.authenticate hr prior calm hk (.inr (.inr (stepNow.premise_mem tag))) with
      ⟨j,h,V,plain,r,hj,lt,hv',_,auth⟩ | leak
    · left
      refine ⟨(j : Rat)+1,⟨j,h,V,rfl,hj,?_⟩,stepTime_lt.mpr lt⟩
      obtain rfl := sameCounter (hv.symm.trans hv')
      have same := encrypted (hr.step_at hj).2.1 auth
      rw [same,unpad] at mp
      rw [hn,mp,tp]
      exact auth
    · exact .inr (.inr leak)
  · obtain ⟨l,u,W,t0,b0,hl,mem⟩ := Quiet.witness calm
    rw [List.getElem?_take] at hl
    split at hl
    case isFalse => contradiction
    rename_i lt
    obtain ⟨p,q,bp,bq,rfl,rfl⟩ := repeatedFields (hr.step_at hl).2.1 mem
    refine .inr (.inl ⟨p,bp,q,bq,(l : Rat)+1,⟨l,u,W,rfl,hl,?_⟩,stepTime_lt.mpr lt⟩)
    simp only [hk]
    exact mem

-- Earlier acceptances are strictly below the current receive position.
theorem noEarlierRead {i j : Nat} {h : G} {V : St} {k v a m c t b q z u : M}
    (hr : Reach seq S) (hi : seq[i]? = some (g,U)) (hj : seq[j]? = some (h,V))
    (ai : accepted s d k n v a m c t ∈ g.actions)
    (aj : accepted s d k n v b q z u ∈ h.actions)
    (lt : i < j) : False := by
  obtain ⟨prior,stepNow,_⟩ := hr.step_at hj
  obtain ⟨x,hk,prem,_⟩ := readsWith stepNow aj
  obtain ⟨e,l,_,seen,held,_⟩ := readPosition s d prior
  obtain ⟨_,hx,hn,_⟩ := held _ _ (stepNow.premise_mem prem)
  rw [hx] at hk
  have prev : (g,U) ∈ seq.take j := List.mem_of_getElem? (i := i) (by simp [lt,hi])
  obtain ⟨f,r,hk',hn',bound⟩ := seen _ prev _ _ _ _ _ _ _ ai
  have eq := (sameKey (hk'.symm.trans hk)).2.2
  have pos := sameCounter (congrArg (nonce x) (hn'.symm.trans hn))
  omega

theorem singleUse : once := by
  rw [once,holds_allTraces_iff _ _ _ _ rfl]
  intro seq S hr _ θ _
  simp only [once.deep]
  tamarin_sat
  rintro s _ d _ k _ n _ v _ a _ m _ c _ t _ b _ q _ z _ u _ qi qj
    ⟨⟨i,gi,Si,rfl,hi,ai⟩,⟨j,gj,Sj,rfl,hj,aj⟩⟩
  rw [stepTime_inj]
  exact Nat.le_antisymm (Nat.le_of_not_lt (noEarlierRead hr hj hi aj ai))
    (Nat.le_of_not_lt (noEarlierRead hr hi hj ai aj))

#print axioms validTag
#print axioms integrity
#print axioms singleUse

/-- A send records its nonce in the counter it consumes, unless it is the
    sender that leaves the counter alone and marks the reuse instead. -/
theorem sentSource (hs : Fire S g U) {k v a m c t : M}
    (ha : Record.sent s d k n v a m c t ∈ g.actions) :
    (∃ z, wrote s d k n v z ∈ g.actions) ∨ repeated s d k ∈ g.actions := by
  have source := Theory.isGroundInstance_of_action hs ha (by simp [Record.sent])
  simp only [rules,isGroundInstance_cons,isGroundInstance_nil,or_false] at source
  rcases source with ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨_,-,rfl⟩ | ⟨σ,-,rfl⟩ | ⟨σ,-,rfl⟩
  all_goals try solve | simp [Rule.inst,Fact.inst,Connect.deep,Receive.deep,Rotate.deep,
    Reveal.deep,Advance.deep,RevealRead.deep,Record.sent] at ha
  all_goals simp [Rule.inst,Fact.inst,Send.deep,Choose.deep,Tag.deep,Repeat.deep,
    Term.inst_app,Term.inst_var,Msg.cls_app,Record.sent] at ha
  all_goals obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := ha
  · simp only [Rule.inst,Fact.inst,Send.deep,Term.inst_app,Term.inst_var,Msg.cls_app,List.map]
    exact .inl ⟨_,List.Mem.head _⟩
  · simp only [Rule.inst,Fact.inst,Choose.deep,Term.inst_app,Term.inst_var,Msg.cls_app,List.map]
    exact .inl ⟨_,List.Mem.head _⟩
  · simp only [Rule.inst,Fact.inst,Tag.deep,Term.inst_app,Term.inst_var,Msg.cls_app,List.map]
    exact .inl ⟨_,List.Mem.head _⟩
  · simp only [Rule.inst,Fact.inst,Repeat.deep,Term.inst_app,Term.inst_var,Msg.cls_app,List.map,
      repeated]
    exact .inr (.tail _ (List.Mem.head _))

theorem reuseNeeded : sharedNonce := by
  rw [sharedNonce,holds_allTraces_iff _ _ _ _ rfl]
  intro seq S hr _ θ _
  simp only [sharedNonce.deep]
  tamarin_sat
  rintro s _ d _ k _ n _ v _ a _ m _ c _ t _ q _ b _ r _ w _ z _ y _ u _ qi qj
    ⟨⟨i,g,U,rfl,hi,ai⟩,⟨j,h,V,rfl,hj,aj⟩,order⟩
  rcases sentSource (hr.step_at hi).2.1 ai with ⟨z0,wi⟩ | rep
  · rcases sentSource (hr.step_at hj).2.1 aj with ⟨z1,wj⟩ | rep
    · have same : i = j := Nat.le_antisymm (Nat.le_of_not_lt (noPrevious hr hj hi wj wi))
        (Nat.le_of_not_lt (noPrevious hr hi hj wi wj))
      have lt := stepTime_lt.mp order
      rw [same] at lt
      exact absurd lt (Nat.lt_irrefl j)
    · obtain ⟨e0,f0,be,bf,eqe,eqf⟩ := repeatedFields (hr.step_at hj).2.1 rep
      rw [eqe,eqf] at rep
      exact ⟨e0,be,f0,bf,(j : Rat)+1,j,h,V,rfl,hj,rep⟩
  · obtain ⟨e0,f0,be,bf,eqe,eqf⟩ := repeatedFields (hr.step_at hi).2.1 rep
    rw [eqe,eqf] at rep
    exact ⟨e0,be,f0,bf,(i : Rat)+1,i,g,U,rfl,hi,rep⟩

#print axioms reuseNeeded

def naming (i : Nat) : EquationModel FV PV (Path → Bool) where
  fresh j _ := decide (i = j)
  pub _ _ := false
  app f xs := match f.text,xs with
    | "pair", [x,y] => fun
      | [] => false
      | false :: p => x p
      | true :: p => y p
    | "fst", [x] => fun p => x (false :: p)
    | "snd", [x] => fun p => x (true :: p)
    | "fieldXor", [x,y] => fun p => x p ^^ y p
    | _,_ => fun _ => false

theorem namingSound (i : Nat) : (naming i).Respects E := by
  intro e he θ
  change e ∈ [E[0], E[1], E[2], E[3], E[4], E[5], E[6], E[7], E[8]] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  funext p
  let c (k : Nat) := (naming i).eval (θ k) p
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · exact Bool.xor_assoc (c 0) (c 1) (c 2)
  · exact Bool.xor_comm (c 0) (c 1)
  · exact Bool.xor_false (c 0)
  · exact Bool.xor_self (c 0)
  · rfl
  · rfl
  · rfl

/-- A second view, counting one public constant inside an XOR. Fresh names,
    blocks, masks and the hash subkey are invisible to it, so it respects
    every equation, the additivity of the block reading included. -/
def labelled (q : PV) : EquationModel FV PV (Path → Bool) where
  fresh _ _ := false
  pub p _ := decide (p = q)
  app f xs := match f.text,xs with
    | "pair", [x,y] => fun
      | [] => false
      | false :: p => x p
      | true :: p => y p
    | "fst", [x] => fun p => x (false :: p)
    | "snd", [x] => fun p => x (true :: p)
    | "fieldXor", [x,y] => fun p => x p ^^ y p
    | _,_ => fun _ => false

theorem labelledSound (q : PV) : (labelled q).Respects E := by
  intro e he θ
  change e ∈ [E[0], E[1], E[2], E[3], E[4], E[5], E[6], E[7], E[8]] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  funext p
  let c (k : Nat) := (labelled q).eval (θ k) p
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · exact Bool.xor_assoc (c 0) (c 1) (c 2)
  · exact Bool.xor_comm (c 0) (c 1)
  · exact Bool.xor_false (c 0)
  · exact Bool.xor_self (c 0)
  · rfl
  · rfl
  · rfl

/-- Two messages differ once one constant occurs an odd number of times in
    the first and an even number in the second. -/
theorem countApart {x y : Raw} (q : PV)
    (cmp : (labelled q).onClass (labelledSound q) (Msg.cls E x) [] ≠
      (labelled q).onClass (labelledSound q) (Msg.cls E y) []) :
    Msg.cls E x ≠ Msg.cls E y := fun same => cmp (by rw [same])

theorem distinctLabels {i j : Nat}
    (eq : Msg.cls E (.fresh i : Raw) = Msg.cls E (.fresh j : Raw)) : i = j := by
  have cmp := congrArg (fun m => (naming i).onClass (namingSound i) m []) eq
  change decide (i = i) = decide (i = j) at cmp
  simpa using cmp

end
open GroundExecution


abbrev V := Value deep.sig
def cid : V := .fresh 0
def fromClient : V := .app "client" [] (by decide)
def fromServer : V := .app "server" [] (by decide)
def root (d : V) : V := .app "initial" [cid,d] (by rfl)
def old : V := root fromClient
def newer : V := .app "update" [old] (by decide)
def num0 : V := .app "zero" [] (by decide)
def num1 : V := .app "succ" [num0] (by decide)
def num2 : V := .app "succ" [num1] (by decide)
def traffic (x : V) : V := .app "writeKey" [x] (by rfl)
def ivFor (x n : V) : V :=
  .app "fieldXor" [.app "writeIV" [x] (by rfl),.app "encode" [n] (by rfl)] (by rfl)
def body (x n : V) : V := .app "privateBlock" [x,n] (by rfl)
def connect : GroundBindings deep.sig :=
  { publicNames := [("c","alice"),("s","bob")], fresh := [("cid",0)] }
def header : V := .pub "header"
def current (d x n : V) : GroundBindings deep.sig :=
  { messages := [("s",cid),("d",d),("x",x),("n",n),("a",header)] }

-- One server record followed by a server disclosure. The client sends
-- two records, rotates, exposes its current secret and sends again.
def num3 : V := .app "succ" [num2] (by decide)
def control : V := .pub "key_update"
def updateBlock (n : V) : GroundBindings deep.sig :=
  { messages := ("m",control) :: (current fromClient old n).messages }

def run : List (Application deep) :=
  [fresh deep 0, publicName deep "alice", publicName deep "bob",
   send deep (.pub "alice"), send deep (.pub "bob"),
   GroundBindings.protocolStep deep 0 (by decide) connect,
   publicName deep "header", send deep header,
   GroundBindings.protocolStep deep 1 (by decide) (current fromServer (root fromServer) num0),
   GroundBindings.protocolStep deep 6 (by decide) (current fromServer (root fromServer) num1),
   send deep header,
   GroundBindings.protocolStep deep 1 (by decide) (current fromClient old num0),
   send deep header,
   GroundBindings.protocolStep deep 1 (by decide) (current fromClient old num1),
   publicName deep "key_update", send deep control, send deep header,
   GroundBindings.protocolStep deep 2 (by decide) (updateBlock num2),
   GroundBindings.protocolStep deep 5 (by decide) (current fromClient old num3),
   GroundBindings.protocolStep deep 6 (by decide) (current fromClient newer num0),
   observe deep newer, send deep newer, send deep header,
   GroundBindings.protocolStep deep 1 (by decide) (current fromClient newer num0)]

theorem different : ¬ EqE E (traffic old).term (traffic newer).term := by
  intro h
  have eq := Msg.cls_eq_iff.mpr h
  simp only [traffic,old,newer,root,cid,fromClient,Value.app,List.map,Msg.cls_app] at eq
  have bad := sameKey (s := Msg.cls E (.fresh 0)) (d := client) (t := Msg.cls E (.fresh 0))
    (b := client) (e := 0) (j := 1) eq
  exact Nat.zero_ne_one bad.2.2

theorem rotation : Ghash.executable := by
  change ∃ tr, deep.IsAdmissibleTrace tr ∧ Models deep.sig tr Ghash.executable.deep.formula
  refine ⟨actionsTrace run,⟨isTrace_distinctFresh (by decide) (by decide) distinctLabels,?_⟩,?_⟩
  · intro ρ h
    have none : deep.restrictions = [] := rfl
    simp [none] at h
  · intro θ _
    simp only [Ghash.executable.deep,Sat,Valuation.updMsg,Valuation.updTime,Fact.inst,
      Term.inst_app,Term.inst_var,List.map,Var.mk.injEq,String.reduceEq,and_true,reduceIte]
    exact ⟨cid.term,cid.built,(root fromServer).term,(root fromServer).built,old.term,old.built,
      (traffic old).term,(traffic old).built,(traffic newer).term,(traffic newer).built,
      (ivFor old num0).term,(ivFor old num0).built,(ivFor old num1).term,(ivFor old num1).built,
      (body old num0).term,(body old num0).built,(body old num1).term,(body old num1).built,
      (body newer num0).term,(body newer num0).built,(ivFor newer num0).term,(ivFor newer num0).built,
      ((10 : Nat) : Rat),((12 : Nat) : Rat),((14 : Nat) : Rat),((19 : Nat) : Rat),
      ((20 : Nat) : Rat),((22 : Nat) : Rat),((24 : Nat) : Rat),
      ⟨10,rfl,⟨by decide,by decide⟩,.head _⟩,
      ⟨12,rfl,⟨by decide,by decide⟩,.head _⟩,
      ⟨14,rfl,⟨by decide,by decide⟩,.head _⟩,
      ⟨19,rfl,⟨by decide,by decide⟩,.head _⟩,
      ⟨20,rfl,⟨by decide,by decide⟩,.head _⟩,
      ⟨22,rfl,⟨by decide,by decide⟩,.head _⟩,
      ⟨24,rfl,⟨by decide,by decide⟩,.head _⟩,
      by decide,by decide,by decide,by decide,by decide,by decide,different⟩

#print axioms different
#print axioms rotation

def distribute : String → List Message → Message
  | "mul", [h, .app "fieldXor" [a,b]] =>
      .app "fieldXor" [.app "mul" [h,a], .app "mul" [h,b]]
  | f, args => .app f args

def reducer : RootReducer E where
  reduce := distribute
  sound := by
    intro f xs
    unfold distribute
    split
    · rename_i h a b
      simp only [Msg.cls_app, List.map]
      exact (linear (Msg.cls E h) (Msg.cls E a) (Msg.cls E b)).symm
    · rfl

def chosenV : V := .pub "known"
def ivV : V := ivFor old num1
def keyV : V := traffic old
def msgV : V := body old num1
def streamV (s : V) : V := .app "textPad" [keyV,s] (by rfl)
def fmt (x : V) : V := .app "toField" [x] (by rfl)
def hashV (x : V) : V := .app "mul" [.app "multiplier" [keyV] (by decide),x] (by rfl)
def sumV (a b : V) : V := .app "fieldXor" [a,b] (by rfl)
def ctV : V := sumV msgV (streamV ivV)
def tagV : V := sumV
  (hashV (sumV (hashV (sumV (hashV (fmt header)) (fmt ctV))) (.app "lengths" [] (by decide))))
  (.app "tagPad" [keyV,ivV] (by decide))


def chosen : GroundBindings deep.sig :=
  { messages := ("m",chosenV) :: (current fromClient old num0).messages }
def receiver : GroundBindings deep.sig :=
  { messages := ("c",ctV) :: (current fromClient old num1).messages }
-- With KeyUpdate at counter two the sender can already reveal its
-- successor when the receiver authenticates the last old-key record.
def controlIV : V := ivFor old num2
def controlCipher : V := sumV control (streamV controlIV)
def controlTag : V := sumV
  (hashV (sumV (hashV (sumV (hashV (fmt header)) (fmt controlCipher))) (.app "lengths" [] (by decide))))
  (.app "tagPad" [keyV,controlIV] (by decide))
def checkControl : GroundBindings deep.sig :=
  { messages := [("v",controlIV),("c",controlCipher),("t",controlTag)] ++
      (current fromClient old num2).messages }

theorem onlyAt {as : List (Application deep)} {q : Rat} {f : F} {i : Nat}
    (seen : (actionsTrace as).actionOccursAt f q) (only : positions as f.name = [i]) :
    q = ((i+1 : Nat) : Rat) := by
  obtain ⟨j,h,rfl⟩ := position_of_occurs seen
  rw [only] at h
  obtain rfl := List.mem_singleton.mp h
  rfl

noncomputable def cls (x : V) : M := Msg.cls E x.term

-- Delivery at counter zero, reused across keys.
namespace UpdateTrace

def stream (x : V) : V := .app "textPad" [traffic x,ivFor x num0] (by rfl)
def encrypted (x m : V) : V := sumV m (stream x)
def hash (x a : V) : V := .app "mul" [.app "multiplier" [traffic x] (by rfl),a] (by rfl)
def mask (x : V) : V := .app "tagPad" [traffic x,ivFor x num0] (by rfl)
def tag (x c : V) : V := sumV
  (hash x (sumV (hash x (sumV (hash x (fmt header)) (fmt c))) (.app "lengths" [] (by decide))))
  (mask x)
def tagAtReceiver (x c : V) : V := sumV
  (hash x (sumV (sumV (hash x (hash x (fmt header))) (hash x (fmt c))) (.app "lengths" [] (by decide))))
  (mask x)
def recv (x m : V) : GroundBindings deep.sig :=
  { messages := [("v",ivFor x num0),("c",encrypted x m),("t",tag x (encrypted x m))] ++
      (current fromClient x num0).messages }

def deliver (x m : V) : List (Application deep) :=
  let c := encrypted x m
  let t := tag x c
  [observe deep c, observe deep t, send deep header, send deep c, send deep t,
   GroundBindings.protocolStep deep 4 (by decide) (recv x m)]

theorem decoded (x m : V) :
    let c := encrypted x m
    accepted (cls cid) (cls fromClient) (cls (traffic x)) (cls num0) (cls (ivFor x num0))
      (cls header) (cls m) (cls c) (cls (tag x c)) ∈
    [accepted (cls cid) (cls fromClient) (cls (traffic x)) (cls num0) (cls (ivFor x num0))
      (cls header) (cls (sumV c (stream x))) (cls c) (cls (tagAtReceiver x c))] := by
  intro c
  have plain : cls (sumV c (stream x)) = cls m := by
    simp only [cls,c,encrypted,sumV,Value.app,List.map,Msg.cls_app]
    exact unpad _ _
  have tags : cls (tagAtReceiver x c) = cls (tag x c) := by
    simp only [cls,tagAtReceiver,tag,hash,fmt,sumV,mask,traffic,Value.app,List.map,Msg.cls_app]
    exact calculation (key (cls x)) (cls (ivFor x num0)) (cls header) (cls c)
  simp [plain,tags]

end UpdateTrace

def transfer : List (Application deep) :=
  [fresh deep 0, publicName deep "alice", publicName deep "bob",
   send deep (.pub "alice"), send deep (.pub "bob"),
   GroundBindings.protocolStep deep 0 (by decide) connect,
   publicName deep "header", send deep header, publicName deep "known",send deep chosenV,
   GroundBindings.protocolStep deep 2 (by decide) chosen] ++
  UpdateTrace.deliver old chosenV ++
  [send deep header,
   GroundBindings.protocolStep deep 1 (by decide) (current fromClient old num1),
   observe deep ctV,observe deep tagV,send deep header,send deep ctV,send deep tagV,
   GroundBindings.protocolStep deep 4 (by decide) receiver,
   publicName deep "key_update", send deep control, send deep header,
   GroundBindings.protocolStep deep 2 (by decide) (updateBlock num2),
   GroundBindings.protocolStep deep 5 (by decide) (current fromClient old num3),
   GroundBindings.protocolStep deep 6 (by decide) (current fromClient newer num0),
   observe deep newer,send deep newer,
   observe deep controlCipher,observe deep controlTag,send deep header,send deep controlCipher,send deep controlTag,
   GroundBindings.protocolStep deep 4 (by decide) checkControl,
   GroundBindings.protocolStep deep 7 (by decide) checkControl,
   GroundBindings.protocolStep deep 8 (by decide) (current fromClient newer num0)]

theorem deliveryTrace : IsTrace deep.sig deep.protocolAndDeductionRules (actionsTrace transfer) :=
  isTraceWith_distinctFresh (rep := reducer.representatives) (by decide) (by decide) distinctLabels

theorem canDeliver : Ghash.delivery := by
  change ∃ tr, deep.IsAdmissibleTrace tr ∧ Models deep.sig tr Ghash.delivery.deep.formula
  refine ⟨_, ⟨deliveryTrace, ?_⟩, ?_⟩
  · intro ρ h
    have none : deep.restrictions = [] := rfl
    simp [none] at h
  · intro θ _
    simp only [Ghash.delivery.deep,Sat,Valuation.updMsg,Valuation.updTime,Fact.inst,
      Term.inst_app,Term.inst_var,List.map,Var.mk.injEq,String.reduceEq,and_true,reduceIte]
    let z := UpdateTrace.tag old (UpdateTrace.encrypted old chosenV)
    refine ⟨cid.term,cid.built,keyV.term,keyV.built,(ivFor old num0).term,(ivFor old num0).built,
      ivV.term,ivV.built,header.term,header.built,chosenV.term,chosenV.built,
      msgV.term,msgV.built,ctV.term,ctV.built,tagV.term,tagV.built,old.term,old.built,
      (UpdateTrace.encrypted old chosenV).term,(UpdateTrace.encrypted old chosenV).built,z.term,z.built,
      ((11 : Nat) : Rat), ((17 : Nat) : Rat), ((19 : Nat) : Rat), ((25 : Nat) : Rat),
      ((30 : Nat) : Rat), ((31 : Nat) : Rat), ((33 : Nat) : Rat), ((40 : Nat) : Rat), ((41 : Nat) : Rat),
      ⟨11,rfl,⟨by decide,by decide⟩,.tail _ (.tail _ (.head _))⟩,
      ⟨17,rfl,⟨by decide,by decide⟩,UpdateTrace.decoded old chosenV⟩,
      ⟨19,rfl,⟨by decide,by decide⟩,.tail _ (.tail _ (.head _))⟩,
      ⟨25,rfl,⟨by decide,by decide⟩,?_⟩,⟨30,rfl,⟨by decide,by decide⟩,.head _⟩,
      ⟨31,rfl,⟨by decide,by decide⟩,.head _⟩,⟨33,rfl,⟨by decide,by decide⟩,.head _⟩,
      by decide,by decide,by decide,by decide,by decide,by decide,
      ⟨40,rfl,⟨by decide,by decide⟩,.tail _ (.head _)⟩,
      ⟨41,rfl,⟨by decide,by decide⟩,.head _⟩,by decide,by decide,?_,?_,?_⟩
    · let final := sumV ctV (streamV ivV)
      let auth := sumV (hashV (sumV (sumV (hashV (hashV (fmt header))) (hashV (fmt ctV)))
        (.app "lengths" [] (by decide)))) (.app "tagPad" [keyV,ivV] (by decide))
      change (⟨"Accepted",false,[cls cid,cls fromClient,cls keyV,cls num1,cls ivV,cls header,cls msgV,cls ctV,cls tagV]⟩ : F)
        ∈ [⟨"Accepted",false,[cls cid,cls fromClient,cls keyV,cls num1,cls ivV,cls header,cls final,cls ctV,cls auth]⟩]
      have plain : cls final = cls msgV := by
        simp only [cls,final,ctV,sumV,Value.app,List.map,Msg.cls_app]
        exact unpad _ _
      have tags : cls auth = cls tagV := by
        simp only [cls,auth,tagV,hashV,fmt,sumV,keyV,Value.app,List.map,Msg.cls_app]
        exact calculation (cls keyV) (cls ivV) (cls header) (cls ctV)
      simp [plain,tags]
    · intro h
      apply different
      rw [← Msg.cls_eq_iff]
      simp only [traffic,Value.app,Msg.cls_app,List.map]
      exact congrArg key (Msg.cls_eq_iff.mpr h)
    · exact fun _ _ _ seen => onlyAt seen (by decide : positions transfer "Exposed" = [30])
    · exact fun _ _ _ seen => onlyAt seen (by decide : positions transfer "ReadExposed" = [40])

#print axioms canDeliver

-- A public header and a public ciphertext at counter zero.
def publicIV : V := ivFor old num0
def implied : V := sumV chosenV (streamV publicIV)
def publicTag : V := sumV
  (hashV (sumV (hashV (sumV (hashV (fmt header)) (fmt chosenV))) (.app "lengths" [] (by decide))))
  (.app "tagPad" [keyV,publicIV] (by decide))

def twoBlocks : GroundBindings deep.sig :=
  { messages := ("c",chosenV) :: (current fromClient old num0).messages }

def publicRun : List (Application deep) :=
  transfer.take 10 ++
  [GroundBindings.protocolStep deep 3 (by decide) twoBlocks,
   publicName deep "key_update", send deep control, send deep header,
   GroundBindings.protocolStep deep 2 (by decide) (updateBlock num1),
   GroundBindings.protocolStep deep 5 (by decide) (current fromClient old num2),
   GroundBindings.protocolStep deep 6 (by decide) (current fromClient newer num0),
   observe deep newer, send deep newer,
   observe deep publicTag, send deep header, send deep chosenV, send deep publicTag,
   GroundBindings.protocolStep deep 4 (by decide) twoBlocks,
   GroundBindings.protocolStep deep 8 (by decide) (current fromClient old num1),
   observe deep old, send deep old]

theorem publicTrace : IsTrace deep.sig deep.protocolAndDeductionRules (actionsTrace publicRun) :=
  isTraceWith_distinctFresh (rep := reducer.representatives) (by decide) (by decide) distinctLabels

theorem publicDelivery : Ghash.publicBlocks := by
  change ∃ tr, deep.IsAdmissibleTrace tr ∧ Models deep.sig tr Ghash.publicBlocks.deep.formula
  refine ⟨_, ⟨publicTrace, ?_⟩, ?_⟩
  · intro ρ h
    have none : deep.restrictions = [] := rfl
    simp [none] at h
  · intro θ _
    simp only [Ghash.publicBlocks.deep,Sat,Valuation.updMsg,Valuation.updTime,Fact.inst,
      Term.inst_app,Term.inst_var,List.map,Var.mk.injEq,String.reduceEq,and_true,reduceIte]
    refine ⟨cid.term,cid.built,keyV.term,keyV.built,publicIV.term,publicIV.built,
      implied.term,implied.built,publicTag.term,publicTag.built,old.term,old.built,
      ((11 : Nat) : Rat), ((16 : Nat) : Rat), ((17 : Nat) : Rat),
      ((19 : Nat) : Rat), ((23 : Nat) : Rat), ((24 : Nat) : Rat),
      ((25 : Nat) : Rat), ((27 : Nat) : Rat),
      ⟨11,rfl,⟨by decide,by decide⟩,.tail _ (.tail _ (.head _))⟩,
      ⟨11,rfl,⟨by decide,by decide⟩,.tail _ (.head _)⟩,
      ⟨16,rfl,⟨by decide,by decide⟩,.head _⟩,⟨17,rfl,⟨by decide,by decide⟩,.head _⟩,
      ⟨19,rfl,⟨by decide,by decide⟩,.head _⟩,⟨23,rfl,⟨by decide,by decide⟩,.head _⟩,
      ⟨24,rfl,⟨by decide,by decide⟩,?_⟩,
      ⟨25,rfl,⟨by decide,by decide⟩,.head _⟩,⟨27,rfl,⟨by decide,by decide⟩,.head _⟩,
      by decide,by decide,by decide,by decide,by decide,by decide,by decide,
      fun _ _ _ seen => onlyAt seen (by decide : positions publicRun "Exposed" = [16]),
      fun _ _ _ seen => onlyAt seen (by decide : positions publicRun "ReadExposed" = [24])⟩
    let auth := sumV (hashV (sumV (sumV (hashV (hashV (fmt header))) (hashV (fmt chosenV)))
      (.app "lengths" [] (by decide)))) (.app "tagPad" [keyV,publicIV] (by decide))
    change (⟨"Accepted",false,[cls cid,cls fromClient,cls keyV,cls num0,cls publicIV,cls header,
      cls implied,cls chosenV,cls publicTag]⟩ : F)
      ∈ [⟨"Accepted",false,[cls cid,cls fromClient,cls keyV,cls num0,cls publicIV,cls header,
        cls implied,cls chosenV,cls auth]⟩]
    have tags : cls auth = cls publicTag := by
      simp only [cls,auth,publicTag,hashV,fmt,sumV,keyV,Value.app,List.map,Msg.cls_app]
      exact calculation (cls keyV) (cls publicIV) (cls header) (cls chosenV)
    simp [tags]

#print axioms publicDelivery


-- One old-key control record and one new-key private record, both at zero.
namespace UpdateTrace
def steps : List (Application deep) :=
  transfer.take 8 ++
  [publicName deep "key_update",send deep control,
   GroundBindings.protocolStep deep 2 (by decide) (updateBlock num0),
   GroundBindings.protocolStep deep 5 (by decide) (current fromClient old num1),
   send deep header,
   GroundBindings.protocolStep deep 1 (by decide) (current fromClient newer num0)] ++
  deliver old control ++
  [GroundBindings.protocolStep deep 7 (by decide) (recv old control)] ++
  deliver newer (body newer num0)

theorem isRun : IsTrace deep.sig deep.protocolAndDeductionRules (actionsTrace steps) :=
  isTraceWith_distinctFresh (rep := reducer.representatives) (by decide) (by decide) distinctLabels

end UpdateTrace

theorem updated : updatedDelivery := by
  change ∃ tr, deep.IsAdmissibleTrace tr ∧ Models deep.sig tr Ghash.updatedDelivery.deep.formula
  refine ⟨_,⟨UpdateTrace.isRun,?_⟩,?_⟩
  · intro ρ h
    have none : deep.restrictions = [] := rfl
    simp [none] at h
  · intro θ _
    simp only [Ghash.updatedDelivery.deep,Sat,Valuation.updMsg,Valuation.updTime,Fact.inst,
      Term.inst_app,Term.inst_var,Term.inst_pub,List.map,Var.mk.injEq,String.reduceEq,and_true,reduceIte]
    let m := body newer num0
    let c := UpdateTrace.encrypted old control
    let b := UpdateTrace.encrypted newer m
    refine ⟨cid.term,cid.built,old.term,old.built,publicIV.term,publicIV.built,
      (ivFor newer num0).term,(ivFor newer num0).built,m.term,m.built,c.term,c.built,
      (UpdateTrace.tag old c).term,(UpdateTrace.tag old c).built,b.term,b.built,
      (UpdateTrace.tag newer b).term,(UpdateTrace.tag newer b).built,
      ((11 : Nat) : Rat), ((12 : Nat) : Rat), ((14 : Nat) : Rat), ((20 : Nat) : Rat),
      ((21 : Nat) : Rat), ((27 : Nat) : Rat),
      ⟨11,rfl,⟨by decide,by decide⟩,.tail _ (.tail _ (.head _))⟩,
      ⟨12,rfl,⟨by decide,by decide⟩,.head _⟩,
      ⟨14,rfl,⟨by decide,by decide⟩,.tail _ (.tail _ (.head _))⟩,
      ⟨20,rfl,⟨by decide,by decide⟩,UpdateTrace.decoded old control⟩,
      ⟨21,rfl,⟨by decide,by decide⟩,.head _⟩,
      ⟨27,rfl,⟨by decide,by decide⟩,UpdateTrace.decoded newer m⟩,
      by decide,by decide,by decide,by decide,by decide,different,?_⟩
    rintro ⟨d,_,y,_,q,h | h⟩
    · obtain ⟨i,mem,_⟩ := position_of_occurs h
      have empty : positions UpdateTrace.steps "Exposed" = [] := by decide
      change i ∈ positions UpdateTrace.steps "Exposed" at mem
      simp [empty] at mem
    · obtain ⟨i,mem,_⟩ := position_of_occurs h
      have empty : positions UpdateTrace.steps "ReadExposed" = [] := by decide
      change i ∈ positions UpdateTrace.steps "ReadExposed" at mem
      simp [empty] at mem

#print axioms UpdateTrace.isRun
#print axioms updated

-- Joux's forbidden attack. Three records at one key and one nonce, then the
-- XOR of the three tags, which is the tag of the XOR of the three ciphertexts.
def blockOne : V := .pub "one"
def blockTwo : V := .pub "two"
def blockThree : V := .pub "three"
def blockMix : V := sumV (sumV blockOne blockTwo) blockThree

/-- The tag the reusing sender releases for ciphertext `c` at counter zero.
    `publicTag` is this tag for the chosen block. -/
def zeroTag (c : V) : V := sumV
  (hashV (sumV (hashV (sumV (hashV (fmt header)) (fmt c))) (.app "lengths" [] (by decide))))
  (.app "tagPad" [keyV,publicIV] (by decide))
def zeroText (c : V) : V := sumV c (streamV publicIV)
def reuse (c : V) : GroundBindings deep.sig :=
  { messages := ("c",c) :: (current fromClient old num0).messages }
def forgedTag : V := sumV (sumV (zeroTag blockOne) (zeroTag blockTwo)) (zeroTag blockThree)
/-- The tag the receiver computes for the XOR of the three ciphertexts. -/
def forgedCheck : V := sumV
  (hashV (sumV (sumV (hashV (hashV (fmt header))) (hashV (fmt blockMix)))
    (.app "lengths" [] (by decide))))
  (.app "tagPad" [keyV,publicIV] (by decide))

def forgery : List (Application deep) :=
  transfer.take 8 ++
  [publicName deep "one", send deep blockOne,
   GroundBindings.protocolStep deep 9 (by decide) (reuse blockOne),
   observe deep (zeroTag blockOne),
   publicName deep "two", send deep header, send deep blockTwo,
   GroundBindings.protocolStep deep 9 (by decide) (reuse blockTwo),
   observe deep (zeroTag blockTwo),
   publicName deep "three", send deep header, send deep blockThree,
   GroundBindings.protocolStep deep 9 (by decide) (reuse blockThree),
   observe deep (zeroTag blockThree),
   construct deep "fieldXor" [zeroTag blockOne,zeroTag blockTwo] (by rfl),
   construct deep "fieldXor" [sumV (zeroTag blockOne) (zeroTag blockTwo),zeroTag blockThree] (by rfl),
   send deep forgedTag]

theorem forgeryTrace : IsTrace deep.sig deep.protocolAndDeductionRules (actionsTrace forgery) :=
  isTraceWith_distinctFresh (rep := reducer.representatives) (by decide) (by decide) distinctLabels

theorem forged : Ghash.forbiddenAttack := by
  change ∃ tr, deep.IsAdmissibleTrace tr ∧ Models deep.sig tr Ghash.forbiddenAttack.deep.formula
  refine ⟨_, ⟨forgeryTrace, ?_⟩, ?_⟩
  · intro ρ h
    have none : deep.restrictions = [] := rfl
    simp [none] at h
  · intro θ _
    simp only [Ghash.forbiddenAttack.deep,Sat,Valuation.updMsg,Valuation.updTime,Fact.inst,
      Term.inst_app,Term.inst_var,Term.inst_pub,List.map,Var.mk.injEq,String.reduceEq,and_true,
      reduceIte]
    refine ⟨cid.term,cid.built,keyV.term,keyV.built,publicIV.term,publicIV.built,
      (zeroText blockOne).term,(zeroText blockOne).built,
      (zeroText blockTwo).term,(zeroText blockTwo).built,
      (zeroText blockThree).term,(zeroText blockThree).built,
      (zeroTag blockOne).term,(zeroTag blockOne).built,
      (zeroTag blockTwo).term,(zeroTag blockTwo).built,
      (zeroTag blockThree).term,(zeroTag blockThree).built,
      ((11 : Nat) : Rat), ((16 : Nat) : Rat), ((21 : Nat) : Rat), ((25 : Nat) : Rat),
      ⟨11,rfl,⟨by decide,by decide⟩,.head _⟩,⟨11,rfl,⟨by decide,by decide⟩,.tail _ (.head _)⟩,
      ⟨16,rfl,⟨by decide,by decide⟩,.head _⟩,⟨16,rfl,⟨by decide,by decide⟩,.tail _ (.head _)⟩,
      ⟨21,rfl,⟨by decide,by decide⟩,.head _⟩,⟨21,rfl,⟨by decide,by decide⟩,.tail _ (.head _)⟩,
      ⟨25,rfl,⟨by decide,by decide⟩,.head _⟩,
      by decide,by decide,by decide,?_,?_,?_,?_,?_⟩
    · rw [← Msg.cls_eq_iff]
      show Msg.cls E forgedTag.term = Msg.cls E forgedCheck.term
      have left : Msg.cls E forgedTag.term =
          fieldXor (fieldXor (serial (cls keyV) (cls publicIV) (cls header) (cls blockOne))
            (serial (cls keyV) (cls publicIV) (cls header) (cls blockTwo)))
            (serial (cls keyV) (cls publicIV) (cls header) (cls blockThree)) := by
        simp only [cls,forgedTag,zeroTag,hashV,fmt,sumV,keyV,Value.app,List.map,Msg.cls_app]
        rfl
      have right : Msg.cls E forgedCheck.term =
          batched (cls keyV) (cls publicIV) (cls header) (cls blockMix) := by
        simp only [cls,forgedCheck,hashV,fmt,sumV,keyV,Value.app,List.map,Msg.cls_app]
        rfl
      have mix : cls blockMix = fieldXor (fieldXor (cls blockOne) (cls blockTwo)) (cls blockThree) := by
        simp only [cls,blockMix,sumV,Value.app,List.map,Msg.cls_app]
        rfl
      rw [left,right,mix,← calculation,← calculation,← calculation,threeTags]
    · rw [← Msg.cls_eq_iff]
      exact countApart (PubConst.const "two") (by decide)
    · rw [← Msg.cls_eq_iff]
      exact countApart (PubConst.const "one") (by decide)
    · rw [← Msg.cls_eq_iff]
      exact countApart (PubConst.const "one") (by decide)
    · rintro ⟨d,_,y,_,q,h | h⟩
      · obtain ⟨i,mem,_⟩ := position_of_occurs h
        have empty : positions forgery "Exposed" = [] := by decide
        change i ∈ positions forgery "Exposed" at mem
        simp [empty] at mem
      · obtain ⟨i,mem,_⟩ := position_of_occurs h
        have empty : positions forgery "ReadExposed" = [] := by decide
        change i ∈ positions forgery "ReadExposed" at mem
        simp [empty] at mem

#print axioms forged

end Ghash
