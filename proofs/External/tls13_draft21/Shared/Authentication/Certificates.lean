import External.tls13_draft21.Shared.Authentication.Confirmed

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace TLS13Draft21.Certificates
open Tamarin.Semantics Marks Credentials
open Transcript (enc arg join)
open Signed (ttPair)
open Confirmed (Evidence)
open Peer (Event)

def rest (m : TheoryTerm) := component (component (component m 1) 0) 1
def signer (r : Rule) (m k : TheoryTerm) (p : Fact TheoryTerm) :=
  Confirmed.shape r p (rest m) &&
  r.premises.contains ⟨"Ltk",true,[arg p 1,k]⟩ &&
  m == Signed.cert (side (Exchange.client p.name)) (arg p 4) (rest m)
def site (ep : Rule × SignatureOccurrence.Site) :=
  match ep.2 with
  | .signature m k => !Signed.signing ep.1 m k || ep.1.premises.any (signer ep.1 m k)
  | _ => true

def validates (r : Rule) (p a : Fact TheoryTerm) :=
  let check := arg a 0
  let tail := rest (component check 1)
  let k := component (component check 2) 0
  Confirmed.shape r p tail &&
    Peer.validate r (side (!Exchange.client p.name)) (arg p 4) (arg p 2) tail k
def source (r : Rule) (a p : Fact TheoryTerm) :=
  let status := component (arg a 3) 1
  a.args == [arg p 0,arg p 1,.pub (side (Exchange.client p.name)),ttPair (arg p 2) status] &&
  (r.actions.any (validates r p) || (Peer.validInput p.name && status == arg p 25 &&
    Transcript.role p.name == side (Exchange.client p.name)))
def check (ep : Rule × Fact TheoryTerm) := ep.1.premises.any (source ep.1 ep.2)

structure Layout (T : Theory) : Prop where
  cert : Confirmed.Layout T
  sites : (SignatureOccurrence.obligations (allRules T)).all site = true
  identity : ((theory T).emitters "CIdentity").all check = true
  postAuth : ((theory T).emitters "CIdentityPost").all check = true

def Paired (T : Theory) (ex : Exe) (t : Rat) (id a who b : Q) :=
  ∃ (i j : Nat) (c : Bool), ∃ k l m mode md tail other,
    t = tick i ∧ j < i ∧ who = lit (side c) ∧
    Evidence T ex i c id a k m mode tail ∧ Evidence T ex j (!c) other b l m md tail

variable {T : Theory} {ex : Exe} (layout : Layout T) (valid : Valid T ex)
    (accept : Finished.Accepts ex.trace)

private theorem data {c d : Bool} {x y u v : Q}
    (eq : Signed.signed (side c) x u = Signed.signed (side d) y v) :
    c = d ∧ x = y ∧ u = v := by
  have sideOK : ∀ b, side b = "client" ∨ side b = "server" := by decide
  obtain ⟨s,h⟩ := Signed.split (sideOK c) (sideOK d) eq
  have msg := (List.cons.inj (Fields.args rfl (Transcript.parts eq).2)).1
  refine ⟨?_,h,(Transcript.parts msg).2⟩
  cases c <;> cases d <;> first | rfl | contradiction

include layout valid accept

theorem certificate {i r σ} (fire : Fired T ex i r σ) {p a : Fact TheoryTerm}
    (hp : p ∈ r.premises) (h : validates r p a = true)
    (clean : ¬ Revealed ex (enc σ (arg p 2)) (tick i)) :
    Paired T ex (tick i) (enc σ (arg p 0)) (enc σ (arg p 1))
      (lit (side (Exchange.client p.name))) (enc σ (arg p 2)) := by
  let base := layout.cert.complete.identity.toSigned
  have ⟨form,test⟩ := Bool.and_eq_true_iff.mp h
  let check := arg a 0
  let tail := rest (component check 1)
  let k := component (component check 2) 0
  let msg := Signed.cert (side (!Exchange.client p.name)) (arg p 4) tail
  have localKey := Confirmed.facts layout.cert valid accept fire hp form
  simp only [Peer.validate,Bool.and_eq_true,List.contains_iff_mem,Peer.accessible,List.any_eq_true] at test
  obtain ⟨⟨⟨pkMem,decl⟩,emits⟩,f,hf,x,hx,visible⟩ := test
  obtain ⟨τ,j,gen,who,bound⟩ := publicKey base.toLayout valid fire _ pkMem rfl
    (owner := enc σ (arg p 2)) (key := k.inst σ) rfl rfl
  have eq := accept _ (.app "true" []) (Term.inst_built ok.natsyms fire.sorted _ decl)
    (.app _ _ rfl (by simp)) _ ((fire.firingAt valid).action _ emits)
  obtain ⟨l,s,κ,m,z,lt,sign,mem,legit,same,shared⟩ := Signed.signingSite base valid fire gen who bound clean
    (data := msg.inst σ) Peer.sigVar f hf x hx visible eq
  have legal := List.all_eq_true.mp layout.sites _ mem
  change (!Signed.signing s m z || s.premises.any (signer s m z)) = true at legal
  simp only [legit,Bool.not_true,Bool.false_or,List.any_eq_true,signer,
    Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq] at legal
  obtain ⟨q,hq,⟨shape,priv⟩,content⟩ := legal
  obtain ⟨ρ,n,made,actor,ltk⟩ := privateKey base.toLayout valid sign _ priv rfl
    (owner := enc κ (arg q 1)) (key := enc κ z) rfl rfl
  have actorEq := actor.symm.trans ((sameOwner base.toLayout valid made gen
    (ltk.trans (shared.trans bound.symm))).trans who)
  change enc κ m = enc σ (Signed.cert _ _ _) at same
  have full : enc κ (Signed.cert (side (Exchange.client q.name)) (arg q 4) (rest m)) =
      enc σ (Signed.cert (side (!Exchange.client p.name)) (arg p 4) tail) :=
    (congrArg (enc κ) content).symm.trans same
  rw [Signed.ground,Signed.ground] at full
  obtain ⟨role,messages,extra⟩ := data full
  have other := Confirmed.facts layout.cert valid accept sign hq shape
  rw [actorEq,role,messages,extra] at other
  exact ⟨i,l,_,_,_,_,_,_,_,_,rfl,lt,rfl,localKey,other⟩

theorem classify {t tid actor role peer} (seen : Event ex.trace t tid actor role peer)
    (clean : ¬ Revealed ex peer t) :
    Paired T ex t tid actor role peer ∨ Peer.ByTicket ex.trace t tid actor role peer := by
  obtain ⟨label,name,a,seen⟩ := seen
  obtain ⟨ep,he,σ,j,fire,time,eq⟩ := Execution.fired_of_action (T := theory T) valid seen
  have validEp : check ep = true := by
    rcases name with rfl | rfl
    · exact List.all_eq_true.mp layout.identity _ he
    · exact List.all_eq_true.mp layout.postAuth _ he
  obtain ⟨p,hp,cases⟩ := List.any_eq_true.mp validEp
  simp only [source,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.any_eq_true] at cases
  obtain ⟨args,why⟩ := cases
  have columns : ep.2.args.map (enc σ) = [tid,actor,role,join peer (join a (lit "auth"))] :=
    congrArg Fact.args eq
  rw [args] at columns
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at columns
  obtain ⟨et,ea,er,pack⟩ := columns
  change lit (side (Exchange.client p.name)) = role at er
  rw [show ttPair _ _ = .app "pair" [_,_] from rfl,Transcript.encPair] at pack
  obtain ⟨epc,status⟩ := Transcript.parts pack
  rw [← et,← ea,← er,← epc,time]
  rw [← epc,time] at clean
  rcases why with ⟨a,_,cert⟩ | ⟨⟨inside,same⟩,sideEq⟩
  · exact .inl (certificate layout valid accept fire hp cert clean)
  · rw [same] at status
    rw [← sideEq]
    exact .inr (Peer.resumed layout.cert.complete.identity.toPeer valid fire hp inside status)

#tamarin_check_axioms classify
end TLS13Draft21.Certificates
