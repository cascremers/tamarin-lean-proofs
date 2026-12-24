import External.tls13_draft21.Shared.KeySchedule.KeyAgreement

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace TLS13Draft21.Issuance
open Tamarin.Semantics Marks Credentials
open Transcript (enc arg join)
open Tickets (track entry)

def Shared (T : Theory) (ex : Exe) (a b k : Q) :=
  ∃ i σ, Fired T ex i R[38] σ ∧ a = External.party σ true ∧
    b = External.party σ false ∧ k = External.secret σ

def Issued (T : Theory) (ex : Exe) (t : Rat) (a b who k : Q) :=
  (who = lit "client" ∧ Shared T ex a b k) ∨ (who = lit "server" ∧ Shared T ex b a k) ∨
    ∃ status, Tickets.Prior ex.trace t ⟨a,b,who,k,status⟩

def Provenance (T : Theory) (ex : Exe) (t : Rat) (e : Tickets.Entry Q) :=
  e.key = lit "0" ∨ Issued T ex t e.actor e.peer e.role e.key

def explicit (r : Rule) :=
  r.conclusions.all fun f =>
    !track f.name || !Tickets.plain f || (entry f).key == .pub "0" || r.name == "out_of_band_psk"

def fromServer (ep : Rule × Fact TheoryTerm) :=
  let a := ep.2
  arg a 2 == .pub "client" || ep.1.premises.any fun p =>
    p.name == "F_State_S2a" && a.args == [arg p 0,arg p 1,.pub "server",
      Derivation.extract (arg p 14) (arg p 18)]

def client (ep : Rule × Fact TheoryTerm) :=
  let a := ep.2
  arg a 2 == .pub "server" || ep.1.premises.any fun p =>
    p.name == "F_State_C2d" && a.args == [arg p 0,arg p 1,.pub "client",
      Signed.ttPair (arg p 2) (component (arg a 3) 1)] &&
    (component (arg a 3) 1 == Identity.fixed ||
      ep.1.actions.contains ⟨"Neq",false,[arg p 15,.pub "na"]⟩)

structure Layout (T : Theory) : Prop where
  agreement : Agreement.Layout T
  raw : (allRules T).all explicit = true
  server : ((theory T).emitters "RHS").all fromServer = true
  identity : ((theory T).emitters "CIdentity").all client = true

variable {T : Theory} {ex : Exe} (layout : Layout T) (valid : Valid T ex)

private theorem issuedLater {i j a b who k} (lt : i < j)
    (h : Issued T ex (tick i) a b who k) : Issued T ex (tick j) a b who k := by
  rcases h with x | y | ⟨s,post⟩
  · exact .inl x
  · exact .inr (.inl y)
  · exact .inr (.inr ⟨s,Tickets.shift lt post⟩)

include layout valid

theorem origin {j r σ} (fire : Fired T ex j r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises)
    (active : track p.name = true) : Provenance T ex (tick j) (Tickets.read (p.inst E σ)) := by
  let ctx := layout.agreement.messages.conditions.traffic.secrets.cert.complete
  induction j using Nat.strongRecOn generalizing r σ p with
  | ind j ih =>
    obtain ⟨ep,he,τ,i,lt,made,same⟩ := fire.origin valid p hp
    obtain ⟨q,hq,mem⟩ := List.mem_flatMap.mp he
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp mem
    have name := congrArg Fact.name same
    change f.name = p.name at name
    have on : track f.name = true := name.symm ▸ active
    have member := (List.mem_filter.mp hf).1
    have chk := List.all_eq_true.mp (List.all_eq_true.mp ctx.identity.input q hq) f member
    simp only [Tickets.check,on,Bool.not_true,Bool.false_or,Bool.or_eq_true,List.any_eq_true] at chk
    rw [← same,Tickets.read_inst]
    rcases chk with (first | ⟨x,hx,cop⟩) | ⟨a,ha,post⟩
    · have h := List.all_eq_true.mp (List.all_eq_true.mp layout.raw q hq) f member
      simp only [on,first,Bool.not_true,Bool.false_or,Bool.or_eq_true,beq_iff_eq] at h
      rcases h with zero | ext
      · left
        change enc τ (entry f).key = _
        rw [zero]
        rfl
      have only : q ∈ (allRules T).filter (·.name == "out_of_band_psk") :=
        List.mem_filter.mpr ⟨hq,beq_iff_eq.mpr ext⟩
      rw [ctx.handshake.external.oob] at only
      obtain rfl := List.mem_singleton.mp only
      change f ∈ [R[38].conclusions[0],R[38].conclusions[1],R[38].conclusions[2],R[38].conclusions[3]] at member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl | rfl | rfl
      · exact .inr (.inl ⟨rfl,i,τ,made,rfl,rfl,rfl⟩)
      · exact .inr (.inr (.inl ⟨rfl,i,τ,made,rfl,rfl,rfl⟩))
      all_goals contradiction
    · simp only [Tickets.copied,Bool.and_eq_true,beq_iff_eq] at cop
      obtain ⟨⟨⟨⟨⟨trackX,actor⟩,peer⟩,role⟩,key⟩,_⟩ := cop
      have before := ih i lt made x hx trackX
      rw [Tickets.read_inst] at before
      simp only [Provenance,Tickets.inst,Tickets.Entry.map,actor,peer,role,key] at before ⊢
      exact before.imp_right (issuedLater lt)
    · have seen := (made.firingAt valid).action a ha
      let w := arg a 3
      let m := component (component (component (component w 1) 1) 1) 1
      refine .inr (.inr (.inr ⟨enc τ (entry f).status,enc τ (arg a 0),enc τ (component w 0),
        enc τ m,tick i,?_,Tickets.earlier lt⟩))
      rw [beq_iff_eq.mp post] at seen
      simp only [Fact.inst,List.map_cons,List.map_nil,packed,Term.inst_app,Transcript.make] at seen
      exact seen

#tamarin_check_axioms origin
end TLS13Draft21.Issuance
