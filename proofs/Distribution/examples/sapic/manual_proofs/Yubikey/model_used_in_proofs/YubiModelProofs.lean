import ProofReuse.YubiKey.Model
import Distribution.examples.sapic.manual_proofs.Yubikey.model_used_in_proofs.Theory
import Distribution.Shared.SharedProofCommands
import Distribution.examples.sapic.manual_proofs.Yubikey.model_used_in_proofs.YubiModelUnlock

/- Check the shared argument in this source theory's environment. -/
run_cmd SharedProofCommands.check "YubiAlgebra.lean" (ProofReuse.YubiKey.Model.YubiAlgebra)
run_cmd SharedProofCommands.check "YubiLinear.lean" (ProofReuse.YubiKey.Model.YubiLinear)
run_cmd SharedProofCommands.check "YubiHistory.lean" (ProofReuse.YubiKey.Model.YubiHistory)
run_cmd SharedProofCommands.check "YubiSnapshot.lean" (ProofReuse.YubiKey.Model.YubiSnapshot)
run_cmd SharedProofCommands.check "YubiOrder.lean" (ProofReuse.YubiKey.Model.YubiOrder)
run_cmd SharedProofCommands.check "YubiResults.lean" (ProofReuse.YubiKey.Model.YubiResults)

namespace Yubikey
open Tamarin.Semantics Counter

theorem no_replay_proof : no_replay := by
  intro tr adm θ _
  rintro ⟨i,j,k,_,p,_,x,_,left,right,neq⟩
  obtain ⟨ex,valid,rfl⟩ := adm.1
  exact neq (unique (ex := ex) (p := cls p) (k := cls k) (a := cls x) valid adm.2 left right)

theorem Login_invalidates_smaller_counters_proof : Login_invalidates_smaller_counters := by
  intro tr adm θ _ i j k _ p _ a ha b hb
  rintro ⟨left,right,z,hz,eq⟩
  obtain ⟨ex,valid,rfl⟩ := adm.1
  exact invalidates (ex := ex) (p := cls p) (k := cls k) (a := cls a) (b := cls b)
    valid adm.2 left right ⟨a,z,ha,hz,rfl,Msg.cls_eq_iff.mpr eq⟩

theorem slightly_weaker_invariant_proof : slightly_weaker_invariant := by
  intro tr adm θ _ i j k _ p _ a ha b hb seen
  obtain ⟨ex,valid,rfl⟩ := adm.1
  rcases ordered (ex := ex) (p := cls p) (k := cls k) (a := cls a) (b := cls b)
    valid adm.2 seen.1 seen.2 with ⟨ij,lt⟩ | ⟨ji,_⟩ | ⟨same,_⟩
  · exact Or.inl ⟨ij,lt.witness⟩
  · exact Or.inr (Or.inl ji)
  · exact Or.inr (Or.inr same)

#tamarin_check_axioms no_replay_proof
#tamarin_check_axioms Login_invalidates_smaller_counters_proof
#tamarin_check_axioms slightly_weaker_invariant_proof

end Yubikey
