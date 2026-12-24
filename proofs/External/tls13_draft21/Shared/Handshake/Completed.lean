import External.tls13_draft21.Shared.Handshake.Flight

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace TLS13Draft21.Completed
open Tamarin.Semantics Marks Credentials
open Transcript (enc arg join)
open Lineage (Session expansion)
open Derivation (rms ms)
open Signed (ttPair)

def Form (r : Rule) (a : Fact TheoryTerm) :=
  let v := arg a 3
  let m := messages v
  a.name != "RRMS" || r.premises.any fun p =>
    Tickets.keyed p.name && Flight.mature p.name &&
    a.args == [arg p 0,arg p 1,.pub (side (Exchange.client p.name)),
      ttPair (component v 0) (ttPair (expansion (arg p 20) m) m)] &&
    Transcript.step (arg p 4) 3 m
def checked (r : Rule) := r.actions.all (Form r)

structure Layout (T : Theory) : Prop where
  handshake : Flight.Layout T
  identity : Inheritance.Layout T
  finish : (allRules T).all checked = true

private theorem role {c d : Bool} (eq : lit (side c) = lit (side d)) : c = d := by
  by_cases same : side c = side d
  · cases c <;> cases d <;> first | rfl | contradiction
  exact False.elim (different same eq)

theorem expanded (σ : Sub) (x m : TheoryTerm) {h : Q} (eq : enc σ x = ms h) :
    enc σ (expansion x m) = rms h (enc σ m) := by
  unfold rms
  rw [← eq]
  simp only [expansion,ttPair,enc,Term.inst_app,Term.inst_pub,List.map_cons,List.map_nil,
    Fields.applied,Transcript.join,Fields.app,lit,Transcript.lit]
  rfl

variable {T : Theory} {ex : Exe} (layout : Layout T) (valid : Valid T ex)
include layout valid

theorem rowKey {tid actor peer key m t} {c : Bool}
    (seen : ex.trace.actionOccursAt (row "RRMS" [tid,actor,lit (side c),join peer (join key m)]) t) :
    ∃ h mode, key = rms h m ∧ Flight.Bound T ex t c tid actor h m mode := by
  obtain ⟨ep,he,σ,i,fired,time,eq⟩ := Execution.fired_of_action (T := theory T) valid seen
  obtain ⟨r,hr,mem⟩ := List.mem_flatMap.mp he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
  have name : a.name = "RRMS" := congrArg Fact.name eq
  have chk := List.all_eq_true.mp (List.all_eq_true.mp layout.finish _ hr) _ (List.mem_filter.mp ha).1
  simp only [Form,name,bne_self_eq_false,Bool.false_or,List.any_eq_true,
    Bool.and_eq_true,beq_iff_eq] at chk
  obtain ⟨p,hp,⟨⟨stage,active⟩,shape⟩,extend⟩ := chk
  have cols : a.args.map (enc σ) = [tid,actor,lit (side c),join peer (join key m)] := congrArg Fact.args eq
  rw [shape] at cols
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at cols
  obtain ⟨rfl,rfl,er,pack⟩ := cols
  have same := role (c := Exchange.client p.name) (d := c) er
  subst c
  rw [show ttPair _ _ = .app "pair" [_,_] from rfl,Transcript.encPair] at pack
  have inner := (Transcript.parts pack).2
  rw [show ttPair _ _ = .app "pair" [_,_] from rfl,Transcript.encPair] at inner
  obtain ⟨rfl,rfl⟩ := Transcript.parts inner
  obtain ⟨_,master,_⟩ := Derivation.chain valid layout.handshake.kdf fired p hp stage
  have bound := Flight.held.mp (Flight.atState layout.handshake valid fired p hp) active
  subst t
  exact ⟨_,_,expanded σ _ _ master,Flight.extend bound extend⟩

def Prior (T : Theory) (ex : Exe) (t : Rat) (c : Bool) (a key : Q) :=
  ∃ id h m mode i, tick i < t ∧ Session ex.trace id a (lit (side c)) key ∧
    key = rms h m ∧ Flight.Bound T ex (tick i) c id a h m mode

theorem previous {c a key b status t}
    (ticket : Tickets.Prior ex.trace t ⟨a,b,lit (side c),key,status⟩) :
    Prior T ex t c a key := by
  obtain ⟨tid,h,m,u,seen,lt⟩ := ticket
  obtain ⟨x,rfl⟩ := Quotient.exists_rep a
  obtain ⟨y,rfl⟩ := Quotient.exists_rep b
  obtain ⟨z,rfl⟩ := Quotient.exists_rep key
  obtain ⟨q,rfl⟩ := Quotient.exists_rep status
  obtain ⟨id,rfl⟩ := Quotient.exists_rep tid
  obtain ⟨hs,rfl⟩ := Quotient.exists_rep h
  obtain ⟨msg,rfl⟩ := Quotient.exists_rep m
  have act : ex.trace.actionOccursAt (post id x (.pub (side c).toUTF8) hs z y q msg) u := by
    simp only [post,payload,Transcript.make]
    exact seen
  have tr : IsTrace sig (theory T).protocolAndDeductionRules ex.trace := ⟨ex,valid,rfl⟩
  obtain ⟨j,b,d,rrms,before,fields⟩ := priorRow (T := T) tr layout.identity.reach (tid := id)
    (actor := x) (role := .pub (side c).toUTF8) (hs := hs) (rms := z) (peer := y) (status := q) (m := msg) act
  rw [(fields rfl).1,(fields rfl).2] at rrms
  simp only [↓reduceIte,Transcript.make] at rrms
  obtain ⟨k,mode,form,bound⟩ := rowKey layout valid (c := c) (tid := cls id) (actor := cls x)
    (peer := cls y) (key := cls z) (m := cls msg) rrms
  obtain ⟨_,_,_,i,_,rfl,_⟩ := Execution.fired_of_action (T := theory T) valid rrms
  exact ⟨_,_,_,_,i,Std.lt_trans before lt,⟨_,_,_,rrms⟩,form,bound⟩

theorem split {t c a key} (src : Enrollment.Source T ex t c a key) :
    External.Assigned T ex c a key ∨ Prior T ex t c a key := by
  rcases src with h | ⟨b,s,h⟩
  · exact .inl h
  · exact .inr (previous layout valid h)

#tamarin_check_axioms split
end TLS13Draft21.Completed
