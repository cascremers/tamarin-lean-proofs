import External.tls13_draft21.Shared.KeySchedule.Derivation
import External.tls13_draft21.Shared.Resumption.Identity

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace TLS13Draft21.Lineage
open Tamarin.Semantics Marks Credentials
open Transcript (arg enc Tr join Recorded Chain)
open Derivation (hs ms rms Has)
open Signed (ttPair)

def Session (tr : Tr) (tid actor role key : Q) :=
  ∃ peer m t, tr.actionOccursAt (row "RRMS" [tid,actor,role,join peer (join key m)]) t

def KeySource (tr : Tr) (actor role key : Q) :=
  key = lit "0" ∨ (∃ n, key = cls (.fresh n)) ∨
    ∃ (e : Tickets.Entry Q), ∃ t, Tickets.Prior tr t e ∧ actor = e.actor ∧ role = e.role ∧ key = e.key

def Linked (tr : Tr) (tid actor role key : Q) :=
  ∃ k xy m nc ns, key = rms (hs k xy) m ∧ Has tr tid actor role (hs k xy) ∧
    KeySource tr actor role k ∧ Chain nc ns m ∧ Recorded tr tid actor role nc ns

def expansion (x m : TheoryTerm) : TheoryTerm :=
  .app "Expand" [x,ttPair (.pub "rms") (.app "h" [m]),.pub "32"]

def matchesRow (r : Rule) (a : Fact TheoryTerm) :=
  let v := arg a 3
  let m := messages v
  a.name != "RRMS" || r.premises.any fun p =>
    Tickets.keyed p.name && Transcript.stages p.name &&
    Transcript.role p.name == Tickets.side p.name &&
    a.args == [arg p 0,arg p 1,.pub (Tickets.side p.name),
      ttPair (component v 0) (ttPair (expansion (arg p 20) m) m)] &&
    Transcript.step (arg p 4) 3 m

def tickets (r : Rule) := r.conclusions.all (Tickets.check r)
def outputs (r : Rule) := r.actions.all (matchesRow r)
def nonceStates : IndexedBudget.Fields := [("F_State_C1",0),("F_State_S0",0),("F_State_S1",0)]

structure Layout (T : Theory) : Prop extends toSigned : Signed.Layout T where
  input : (allRules T).all tickets = true
  kdf : (allRules T).all Derivation.checked = true
  rows : (allRules T).all outputs = true
  rhs : (allRules T).all (IndexedBudget.balanced (pathStates false) [("RHS",0)]) = true
  once : one T "RHS" = true
  nonces : NonceCheck T
  registered : (allRules T).all (IndexedBudget.balanced nonceStates [("RNonces",0)]) = true
  singles : one T "RNonces" = true

private theorem encExpand (σ : Sub) (x m : TheoryTerm) {h : Q} (eq : enc σ x = ms h) :
    enc σ (expansion x m) = rms h (enc σ m) := by
  unfold rms
  rw [← eq]
  simp only [expansion,ttPair,enc,Term.inst_app,Term.inst_pub,List.map_cons,List.map_nil,
    Fields.applied,Transcript.join,Fields.app,lit,Transcript.lit]
  rfl

variable {T : Theory} {ex : Exe} (layout : Layout T) (valid : Valid T ex)
include layout valid

private theorem derive {r : Rule} {i} {σ : Sub} (fire : Fired T ex i r σ)
    (p : Fact TheoryTerm) (hp : p ∈ r.premises)
    (keyed : Tickets.keyed p.name = true) (stage : Transcript.stages p.name = true)
    (role : Transcript.role p.name = Tickets.side p.name)
    {m} (step : Transcript.step (arg p 4) 3 m = true) :
    Linked ex.trace (enc σ (arg p 0)) (enc σ (arg p 1)) (lit (Tickets.side p.name))
      (enc σ (expansion (arg p 20) m)) := by
  obtain ⟨⟨xy,secret⟩,master,seen⟩ := Derivation.chain valid layout.kdf fire p hp keyed
  obtain ⟨chain,record⟩ := Signed.state layout.toSigned valid fire p hp stage
  rw [role] at record
  rw [secret] at master seen
  refine ⟨_,xy,_,_,_,encExpand σ _ _ master,seen,?_,Transcript.extend chain step,record⟩
  have before := Tickets.prior valid layout.input fire p hp (show Tickets.track p.name = true by simp [Tickets.track,keyed])
  rw [Tickets.read_inst] at before
  have store : Tickets.keyStore p.name = false := by
    have distinct : ∀ s ∈ ["F_State_C2b","F_State_C2c","F_State_C2d","F_State_C3",
        "F_State_S2b","F_State_S2c","F_State_S2d","F_State_S3"], Tickets.keyStore s = false := by decide +kernel
    exact distinct _ (List.contains_iff_mem.mp keyed)
  have raw := before.1
  simp only [Tickets.Early,Tickets.inst,Tickets.Entry.map,Tickets.entry,store,
    Bool.false_eq_true,↓reduceIte] at raw
  rcases raw with zero | n | ⟨status,h⟩
  · exact .inl zero
  · exact .inr (.inl n)
  · exact .inr (.inr ⟨_,_,h,rfl,rfl,rfl⟩)

theorem established {tid actor role key : Q} (sess : Session ex.trace tid actor role key) :
    Linked ex.trace tid actor role key := by
  obtain ⟨peer,m,t,seen⟩ := sess
  obtain ⟨ep,he,σ,i,fired,_,eq⟩ := Execution.fired_of_action (T := theory T) valid seen
  obtain ⟨r,hr,mem⟩ := List.mem_flatMap.mp he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
  have name : a.name = "RRMS" := congrArg Fact.name eq
  have chk := List.all_eq_true.mp (List.all_eq_true.mp layout.rows _ hr) _ (List.mem_filter.mp ha).1
  simp only [matchesRow,name,bne_self_eq_false,Bool.false_or,List.any_eq_true,
    Bool.and_eq_true,beq_iff_eq] at chk
  obtain ⟨p,hp,⟨⟨⟨stage,active⟩,side⟩,shape⟩,extend⟩ := chk
  have columns : a.args.map (enc σ) = [tid,actor,role,join peer (join key m)] := congrArg Fact.args eq
  rw [shape] at columns
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at columns
  obtain ⟨et,ea,er,pack⟩ := columns
  rw [show ttPair _ _ = .app "pair" [_,_] from rfl,Transcript.encPair] at pack
  have inner := (Transcript.parts pack).2
  rw [show ttPair _ _ = .app "pair" [_,_] from rfl,Transcript.encPair] at inner
  rw [← et,← ea,← er,← (Transcript.parts inner).1]
  exact derive layout valid fired p hp stage active side extend

theorem rhsUnique {tid a b c d x y : Q}
    (l : Has ex.trace tid a c x) (r : Has ex.trace tid b d y) : x = y := by
  obtain ⟨i,hi⟩ := l
  obtain ⟨j,hj⟩ := r
  have trace : IsTrace sig (theory T).protocolAndDeductionRules ex.trace := ⟨ex,valid,rfl⟩
  have e := IndexedBudget.uniqueTime (T := theory T) _ _ layout.rhs layout.clean trace tid rfl rfl hi hj
  subst j
  have same := Theory.sameTimeAction (T := theory T) trace "RHS" layout.once rfl rfl hi hj
  exact Option.some.inj (col same 3)

theorem nonceUnique {tid a b c d x y u v : Q}
    (l : Recorded ex.trace tid a c x y) (r : Recorded ex.trace tid b d u v) : x = u ∧ y = v := by
  obtain ⟨i,hi⟩ := l
  obtain ⟨j,hj⟩ := r
  have trace : IsTrace sig (theory T).protocolAndDeductionRules ex.trace := ⟨ex,valid,rfl⟩
  have e := IndexedBudget.uniqueTime (T := theory T) _ _ layout.registered layout.clean trace tid rfl rfl hi hj
  subst j
  have same := Theory.sameTimeAction (T := theory T) trace "RNonces" layout.singles rfl rfl hi hj
  exact Transcript.parts (Option.some.inj (col same 3))

theorem sameActor {tid tid' a b c x y : Q}
    (l : Recorded ex.trace tid a c x y) (r : Recorded ex.trace tid' b c x y) : a = b := by
  obtain ⟨i,hi⟩ := l
  obtain ⟨j,hj⟩ := r
  obtain ⟨t,rfl⟩ := Quotient.exists_rep tid
  obtain ⟨t',rfl⟩ := Quotient.exists_rep tid'
  obtain ⟨p,rfl⟩ := Quotient.exists_rep a
  obtain ⟨q,rfl⟩ := Quotient.exists_rep b
  obtain ⟨s,rfl⟩ := Quotient.exists_rep c
  obtain ⟨nonces,e⟩ := Quotient.exists_rep (join x y)
  rw [← e] at hi hj
  exact (sameNonces (T := T) layout.nonces ⟨ex,valid,rfl⟩ (tid := t) (tid2 := t')
    (actor := p) (actor2 := q) (role := s) (nonces := nonces) hi hj).2

#tamarin_check_axioms established
#tamarin_check_axioms sameActor
end TLS13Draft21.Lineage
