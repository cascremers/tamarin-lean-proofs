import External.tls13_draft21.Shared.Secrecy.PairSecret

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace TLS13Draft21.Confirmed
open Tamarin.Semantics Marks Credentials
open Transcript (join enc arg)
open Derivation (rms)
open Flight (Bound)

def FinishedKey (k m : Q) :=
  ∀ x : M, cls x = m → ∃ z : M, cls z = rms k m ∧ Finished.Result z x

theorem same {k k' m} (a : FinishedKey k m) (b : FinishedKey k' m) : k = k' := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep m
  obtain ⟨z,h,one⟩ := a x rfl
  obtain ⟨w,h',two⟩ := b x rfl
  exact (Derivation.sameRms (h.symm.trans ((Finished.agree one two).trans h'))).1

def after (p : Fact TheoryTerm) (a : Fact TheoryTerm) :=
  let w := arg a 3
  a == ⟨"RPostHS",false,[arg p 0,arg p 1,.pub (side (Exchange.client p.name)),
    packed (component w 0) (component (component w 1) 0) (arg p 2)
      (component (component (component (component w 1) 1) 1) 0) (arg p 4)]⟩
def tagged (s : String) (tail : TheoryTerm) :=
  tail == Signed.ttPair (.pub s) (component tail 1)
def shape (r : Rule) (p : Fact TheoryTerm) (tail : TheoryTerm) :=
  Flight.mature p.name && Transcript.role p.name == side (Exchange.client p.name) &&
    (arg p 15 == .pub "na" || (!Exchange.client p.name && tagged "11" tail) ||
      (tagged "13" tail && r.actions.any (after p)))

def Status (c : Bool) (k m mode tail : Q) :=
  mode ≠ lit "0" ∨
    (c = false ∧ ∃ x, tail = join (lit "11") x) ∨
    ((∃ x, tail = join (lit "13") x) ∧ FinishedKey k m)

def Evidence (T : Theory) (ex : Exe) (i : Nat) (c : Bool) (id a k m mode tail : Q) :=
  Bound T ex (tick i) c id a k m mode ∧ Status c k m mode tail

structure Layout (T : Theory) : Prop where
  complete : Completed.Layout T
  verifies : (allRules T).all Finished.check = true

variable {T : Theory} {ex : Exe} (layout : Layout T) (valid : Valid T ex)
    (accept : Finished.Accepts ex.trace)

include layout valid accept

theorem postKey {id a c m mode k peer z secret status t}
    (bound : Bound T ex t c id a k m mode)
    (seen : ex.trace.actionOccursAt (Tickets.record ⟨a,peer,lit (side c),z,status⟩ id secret m) t) :
    FinishedKey k m := by
  intro msg msgEq
  subst m
  obtain ⟨x,rfl⟩ := Quotient.exists_rep a
  obtain ⟨y,rfl⟩ := Quotient.exists_rep peer
  obtain ⟨key,rfl⟩ := Quotient.exists_rep z
  obtain ⟨q,rfl⟩ := Quotient.exists_rep status
  obtain ⟨tid,rfl⟩ := Quotient.exists_rep id
  obtain ⟨h,rfl⟩ := Quotient.exists_rep secret
  have act : ex.trace.actionOccursAt (post tid x (.pub (side c).toUTF8) h key y q msg) t := by
    simp only [post,payload,Transcript.make]
    exact seen
  have tr : IsTrace sig (theory T).protocolAndDeductionRules ex.trace := ⟨ex,valid,rfl⟩
  obtain ⟨j,b,d,rrms,_,fields⟩ := priorRow (T := T) tr layout.complete.identity.reach (tid := tid)
    (actor := x) (role := .pub (side c).toUTF8) (hs := h) (rms := key) (peer := y) (status := q) (m := msg) act
  rw [(fields rfl).1,(fields rfl).2] at rrms
  have result := Finished.binding (T := T) tr accept layout.verifies (tid := tid)
    (actor := x) (who := .pub (side c).toUTF8) (rms := key) (peer := y) (m := msg) rrms
  simp only [↓reduceIte,Transcript.make] at rrms
  obtain ⟨h',md,form,_,_,_,_,rhs',_⟩ := Completed.rowKey layout.complete valid (c := c) (tid := cls tid)
    (actor := cls x) (peer := cls y) (key := cls key) (m := cls msg) rrms
  obtain ⟨_,_,_,_,rhs,_⟩ := bound
  rw [Lineage.rhsUnique layout.complete.identity.toLineage valid rhs' rhs] at form
  exact ⟨key,form,result⟩

theorem facts {i r σ} (fire : Fired T ex i r σ) {p : Fact TheoryTerm}
    (hp : p ∈ r.premises) {tail} (test : shape r p tail = true) :
    Evidence T ex i (Exchange.client p.name) (enc σ (arg p 0)) (enc σ (arg p 1))
      (enc σ (arg p 19)) (enc σ (arg p 4)) (enc σ (arg p 15)) (enc σ tail) := by
  simp only [shape,tagged,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,
    List.any_eq_true] at test
  obtain ⟨⟨stage,_⟩,why⟩ := test
  have localKey := Flight.held.mp (Flight.atState layout.complete.handshake valid fire p hp) stage
  refine ⟨localKey,?_⟩
  rcases why with (regular | ⟨server,tag⟩) | ⟨tag,a,mem,post⟩
  · rw [regular]
    exact .inl (different (a := "na") (b := "0") (by decide))
  · refine .inr (.inl ⟨server,enc σ (component tail 1),?_⟩)
    conv => lhs; rw [tag]
    exact Transcript.encPair ..
  · refine .inr (.inr ⟨⟨enc σ (component tail 1),?_⟩,?_⟩)
    · conv => lhs; rw [tag]
      exact Transcript.encPair ..
    have seen := (fire.firingAt valid).action a mem
    let w := arg a 3
    unfold after at post
    rw [beq_iff_eq.mp post] at seen
    simp only [Fact.inst,List.map_cons,List.map_nil,packed,Term.inst_app,Transcript.make] at seen
    exact postKey layout valid accept (peer := enc σ (arg p 2)) (secret := enc σ (component w 0))
      (z := enc σ (component (component w 1) 0)) (status := enc σ (component (component (component (component w 1) 1) 1) 0))
      localKey seen

omit layout valid accept in
private theorem finishes {k l m mode tail}
    (a : Status true k m mode tail) (b : Status false l m mode tail) (h : mode = lit "0") : k = l := by
  rcases a with ne | ⟨no,_⟩ | ⟨⟨x,rfl⟩,ka⟩
  · exact (ne h).elim
  · contradiction
  rcases b with ne | ⟨_,y,eq⟩ | ⟨_,kb⟩
  · exact (ne h).elim
  · exact False.elim (different (a := "13") (b := "11") (by decide) (Transcript.parts eq).1)
  exact same ka kb

omit accept in
theorem hidden (neq : Identity.NoEqual ex.trace) {i j id id' a b k l m mode md tail w}
    (own : Evidence T ex i true id a k m mode tail) (other : Evidence T ex j false id' b l m md tail)
    (left : Erasure.Uncompromised ex a (tick i)) (right : Erasure.Uncompromised ex b (tick j))
    (safe : Inheritance.Private ex a b w) : ¬ Knowledge.Uses T ex w k ∧ ¬ Knowledge.Uses T ex w l := by
  have mdEq : mode = md := by
    obtain ⟨_,_,_,_,_,⟨_,_,x,p,_⟩,_⟩ := own.1
    obtain ⟨_,_,_,_,_,⟨_,_,y,q,_⟩,_⟩ := other.1
    obtain ⟨rfl,rfl⟩ := Hellos.same x y rfl
    exact p.symm.trans q
  subst md
  by_cases zero : mode = lit "0"
  · obtain rfl := finishes own.2 other.2 zero
    have result := PairSecret.hidden layout.complete valid neq own.1 other.1 left right safe
    exact ⟨result,result⟩
  · exact ⟨Flight.hidden layout.complete.handshake valid own.1 other.1 rfl zero left right w,
      Flight.hidden layout.complete.handshake valid other.1 own.1 rfl zero right left w⟩

#tamarin_check_axioms facts
#tamarin_check_axioms hidden
end TLS13Draft21.Confirmed
