import External.pcs_impossibility.Proposal_PCS_Proof_DEF5_UpdateDynStateAReceiver.Trace
import TamarinDyLean.ProtocolProofs.TerminalBudget
import TamarinDyLean.ProtocolProofs.Coaction

namespace Proposal.PROVE_HonestStepBBeforeDynamicStateLossB
open Tamarin.Semantics PrefixBudget

private def flow : Flow := ⟨["DynamicStateB"],"DynamicStateLossB",1,⟨"sid",.fresh⟩⟩

theorem proof : Proposal.PROVE_HonestStepBBeforeDynamicStateLossB := by
  intro tr adm θ _ sid _ uidA _ idA _ uidB _ idB _ rk1 _ rk2 _ i j ⟨step,loss⟩
  let cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) Proposal.deep.sig.equations
  change tr.actionOccursAt ⟨"HonestStepB",false,[cls sid,cls uidA,cls idA,cls uidB,cls idB,cls rk1]⟩ i at step
  change tr.actionOccursAt ⟨"DynamicStateLossB",false,[cls sid,cls uidA,cls idA,cls uidB,cls idB,cls rk2]⟩ j at loss
  change i < j
  let key := [sid.cls Proposal.deep.sig.equations]
  have noLater := Theory.not_after_terminal adm.1 (by decide +kernel) (sid.cls _)
    (hit flow.states flow.width key) (hit [flow.event] flow.width key)
    (flow.balance (by decide +kernel) Proposal.literal_injective _ [])
    (by change hit ["DynamicStateLossB"] 1 key _ = true; simp [hit,key,cls])
    (flow.uses "HonestStepB" (by decide +kernel) rfl rfl) loss step
  apply Rat.lt_of_le_of_ne (Rat.not_lt.mp noLater)
  rintro rfl
  exact Theory.exclusive_actions adm.1 "HonestStepB" "DynamicStateLossB" rfl rfl (by decide +kernel) step loss

#tamarin_check_axioms proof
end Proposal.PROVE_HonestStepBBeforeDynamicStateLossB

