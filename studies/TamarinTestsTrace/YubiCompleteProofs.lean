import TamarinTestsTrace.YubikeyComplete
import TamarinTestsTrace.SharedProofCommands
import TamarinDyLean.ProtocolProofs.GroundBindings
import TamarinDyLean.ProtocolProofs.StateProvenance
import TamarinDyLean.ProtocolProofs.LinearStages
import TamarinDyLean.ProtocolProofs.AllocationConclusion
import TamarinDyLean.ProtocolProofs.ExecutionAgreement
import TamarinDyLean.ProtocolProofs.TaggedMessage
import TamarinDyLean.ProtocolProofs.EquationModel
import TamarinDyLean.Replay.Kernel


/- Check the shared argument in this source theory's environment. -/
run_cmd SharedProofCommands.check "YubiManualBase.lean" (include_str "YubiManualBase.lean")
run_cmd SharedProofCommands.check "YubiAlgebra.lean" (include_str "YubiAlgebra.lean")
run_cmd SharedProofCommands.check "YubiManualUnlock.lean" (include_str "YubiManualUnlock.lean")
run_cmd SharedProofCommands.check "YubiLinear.lean" (include_str "YubiLinear.lean")
run_cmd SharedProofCommands.check "YubiHistory.lean" (include_str "YubiHistory.lean")
run_cmd SharedProofCommands.check "YubiSnapshot.lean" (include_str "YubiSnapshot.lean")
run_cmd SharedProofCommands.check "YubiOrder.lean" (include_str "YubiOrder.lean")
run_cmd SharedProofCommands.check "YubiResults.lean" (include_str "YubiResults.lean")

namespace Yubikey
open Tamarin.Semantics Counter

theorem no_replay_proof : no_replay := by
  intro tr adm θ _
  rintro ⟨i,j,p,_,k,_,x,_,⟨left,right⟩,neq⟩
  obtain ⟨ex,valid,rfl⟩ := adm.1
  exact neq (unique (ex := ex) (p := cls p) (k := cls k) (a := cls x) valid adm.2 left right)

theorem Login_invalidates_smaller_counters_proof : Login_invalidates_smaller_counters := by
  intro tr adm θ _ p _ k _ a ha b hb i j
  rintro ⟨⟨left,right⟩,z,hz,eq⟩
  obtain ⟨ex,valid,rfl⟩ := adm.1
  exact invalidates (ex := ex) (p := cls p) (k := cls k) (a := cls a) (b := cls b)
    valid adm.2 left right ⟨a,z,ha,hz,rfl,Msg.cls_eq_iff.mpr eq⟩

theorem slightly_weaker_invariant_proof : slightly_weaker_invariant := by
  intro tr adm θ _ p _ k _ a ha b hb i j seen
  obtain ⟨ex,valid,rfl⟩ := adm.1
  rcases ordered (ex := ex) (p := cls p) (k := cls k) (a := cls a) (b := cls b)
    valid adm.2 seen.1 seen.2 with ⟨ij,lt⟩ | ⟨ji,_⟩ | ⟨same,_⟩
  · exact Or.inl (Or.inl ⟨ij,lt.witness⟩)
  · exact Or.inl (Or.inr ji)
  · exact Or.inr same

#tamarin_check_axioms no_replay_proof
#tamarin_check_axioms Login_invalidates_smaller_counters_proof
#tamarin_check_axioms slightly_weaker_invariant_proof

end Yubikey
