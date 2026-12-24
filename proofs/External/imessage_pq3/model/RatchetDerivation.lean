import External.imessage_pq3.model.RatchetInputs

namespace iMessagePQ3.RatchetDerivation
open Tamarin.Semantics GroundExecution SessionIndex SignatureViews SendingRatchet
open SessionEvents (T R Q row)
open RatchetKeys (Material V)
open DerivedKnowledge (hk)
open RatchetInputs (Salt)
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

def Input (ex : Exe) (key : Q) := ∃ i σ, Execution.Fired T ex i rules[40] σ ∧
  (cls (msg σ "x1") = key ∨ cls (msg σ "x2") = key)

theorem openSalt {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (used : Execution.Fired T ex i rules[40] σ) (x y : M) (salt : Salt (cls y))
    (eq : cls (msg σ "x1") = cls (hk x y)) :
    ∃ j τ, Execution.Fired T ex j rules[40] τ ∧ cls (msg τ "x1") = cls x ∧ cls (msg τ "x2") = cls y := by
  rcases SeedOrigin.origin valid used rules[40].premises[0] (List.getElem_mem ..) (.var ⟨"x1",.msg⟩)
    (by decide +kernel) x y eq salt.untagged with found | ⟨⟨a,b,impossible⟩,_⟩
  · exact found
  · exact (salt.notPair a b impossible).elim

theorem used {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (k : Kind) {i ρ}
    (issue : Execution.Fired T ex i k.send.rule ρ) (m : Material) (fromRatchet : m = k.material valid issue)
    {j σ} (project : Execution.Fired T ex j rules[41] σ) (same : cls (msg σ "x1") = cls m.seed.term) :
    (Input ex (cls m.dh.term) ∧ Input ex (cls m.previous.term) ∧ Input ex (cls m.kem.term)) ∨
    SeedOrigin.DisclosedHalf ex (RatchetKeys.derive (RatchetKeys.derive m.dh m.previous) m.kem).term m.context.term := by
  obtain rfl := fromRatchet
  let m := k.material valid issue
  let inner := RatchetKeys.derive m.dh m.previous
  let mid := RatchetKeys.derive inner m.kem
  rcases SeedOrigin.origin valid project rules[41].premises[0] (List.getElem_mem ..) (.var ⟨"x1",.msg⟩)
    (by decide +kernel) mid.term m.context.term same (RatchetInputs.contextUntagged valid k issue) with
    ⟨u,ν,outer,atMid,_⟩ | logged
  · have ⟨kemSalt,priorSalt⟩ := RatchetInputs.salts valid k issue
    obtain ⟨v,τ,stage,atInner,atKem⟩ := openSalt valid outer inner.term m.kem.term kemSalt atMid
    obtain ⟨w,μ,base,dh,previous⟩ := openSalt valid stage m.dh.term m.previous.term priorSalt atInner
    exact Or.inl ⟨⟨w,μ,base,Or.inl dh⟩,⟨w,μ,base,Or.inr previous⟩,⟨v,τ,stage,Or.inr atKem⟩⟩
  · exact Or.inr logged

end iMessagePQ3.RatchetDerivation
