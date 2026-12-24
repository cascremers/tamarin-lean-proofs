import External.tls13_draft21.Shared.Authentication.FinishedMAC

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace TLS13Draft21.Delivery
open Tamarin.Semantics Marks Credentials
open Transcript (enc arg join field Chain Recorded)
open Signed (ttPair)
open FinishedMAC (Sent complete message)
open Derivation (hs Has)

def Prior (ex : Exe) (t : Rat) (id a who nc ns : Q) :=
  ∃ j, ex.trace.actionOccursAt (row "RNonces" [id,a,who,join nc ns]) j ∧ j < t

def Source (ex : Exe) (a who h : Q) :=
  ∃ k xy, h = hs k xy ∧ Lineage.KeySource ex.trace a who k

def Output (T : Theory) (ex : Exe) (t : Rat) (c : Bool) (h m : Q) :=
  ∃ j id a md nc ns, j < t ∧
    ex.trace.actionOccursAt (row "RTranscript" [id,a,lit (side c),complete c h m]) j ∧
    Flight.Bound T ex j c id a h m md ∧ Source ex a (lit (side c)) h ∧ Chain nc ns m ∧
    Prior ex j id a (lit (side c)) nc ns

def issued (ex : Exe) (t : Rat) (f : G) :=
  Transcript.stages f.name = true → Prior ex t (field f 0) (field f 1)
    (lit (Transcript.role f.name)) (field f 5) (field f 6)

theorem atState {ex : Exe} {t : Rat} {p : Fact TheoryTerm} {σ : Sub} :
    issued ex t (p.inst E σ) ↔ (Transcript.stages p.name = true →
      ∃ j, ex.trace.actionOccursAt ((Transcript.source p).inst E σ) j ∧ j < t) := by
  simp only [issued,Prior,show (p.inst E σ).name = p.name from rfl,Transcript.atField]
  simp only [Transcript.source,Fact.inst,List.map_cons,List.map_nil,enc,Term.inst_app,Transcript.make]
  rfl

variable {T : Theory} {ex : Exe} (layout : Lineage.Layout T) (valid : Valid T ex)

include layout valid

theorem earlier {j r σ} (fire : Fired T ex j r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises) :
    issued ex (tick j) (p.inst E σ) := by
  induction j using Nat.strongRecOn generalizing r σ p with
  | ind j ih =>
    obtain ⟨ep,he,τ,i,lt,here,same⟩ := fire.origin valid p mem
    obtain ⟨q,hq,mc⟩ := List.mem_flatMap.mp he
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp mc
    rw [← same,atState]
    intro on
    have chk := List.all_eq_true.mp (List.all_eq_true.mp layout.transcript q hq) _
      (List.mem_append_left _ (List.mem_filter.mp hf).1)
    simp only [Transcript.stateCheck,Bool.and_eq_true,Bool.or_eq_true,on,Bool.not_true,Bool.false_or] at chk
    rcases chk.2 with first | copied
    · simp only [Transcript.startCheck,Bool.and_eq_true,List.contains_iff_mem] at first
      exact ⟨_,(here.firingAt valid).action _ first.1.2,Tickets.earlier lt⟩
    simp only [Transcript.nextCheck,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at copied
    obtain ⟨x,mx,⟨stage,eq⟩,_⟩ := copied
    obtain ⟨j',prior,before⟩ := atState.mp (ih i lt here x mx) stage
    rw [eq] at prior
    exact ⟨_,prior,Std.lt_trans before (Tickets.earlier lt)⟩

private theorem inputKey {r : Rule} {i} {σ : Sub} (fire : Fired T ex i r σ)
    (p : Fact TheoryTerm) (hp : p ∈ r.premises) (keyed : Tickets.keyed p.name = true) :
    Source ex (enc σ (arg p 1)) (lit (Tickets.side p.name)) (enc σ (arg p 19)) := by
  obtain ⟨⟨xy,secret⟩,_,_⟩ := Derivation.chain valid layout.kdf fire p hp keyed
  refine ⟨_,xy,secret,?_⟩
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

theorem delivered (ctx : Flight.Layout T) {t c h m}
    (sent : Sent T ex t c h m) : Output T ex t c h m := by
  obtain ⟨j,r,σ,p,x,lt,fire,hp,form,rfl,rfl,rfl⟩ := sent
  simp only [FinishedMAC.honest,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at form
  obtain ⟨⟨⟨⟨⟨⟨⟨mature,keyed⟩,role⟩,stage⟩,who⟩,_⟩,step⟩,emit⟩ := form
  have prior := earlier layout valid fire p hp stage
  simp only [Transcript.atField,show (p.inst E σ).name = p.name from rfl,who] at prior
  have chain := (Signed.state layout.toSigned valid fire p hp stage).1
  have source := inputKey layout valid fire p hp keyed
  rw [role] at source
  have bound := Flight.extend (Flight.held.mp (Flight.atState ctx valid fire p hp) mature) step
  refine ⟨_,_,_,_,_,_,lt,?_,bound,source,Transcript.extend chain step,prior⟩
  have seen := (fire.firingAt valid).action _ emit
  let c := Exchange.client p.name
  let z := message x
  change ex.trace.actionOccursAt (row "RTranscript" [enc σ (arg p 0),enc σ (arg p 1),lit (side c),
    enc σ (FinishedMAC.full z (FinishedMAC.mac c (arg p 19) z))]) (tick j) at seen
  unfold FinishedMAC.full at seen
  rw [Transcript.encPair,Transcript.encPair,FinishedMAC.digest] at seen
  exact seen

#tamarin_check_axioms delivered
end TLS13Draft21.Delivery
