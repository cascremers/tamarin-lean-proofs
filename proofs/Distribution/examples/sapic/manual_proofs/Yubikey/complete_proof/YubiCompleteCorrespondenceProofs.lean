import Distribution.examples.sapic.manual_proofs.Yubikey.complete_proof.Theory
import Distribution.examples.sapic.manual_proofs.Yubikey.complete_proof.YubiCompleteProofs

run_cmd SharedProofCommands.check "YubiOwner.lean" (include_str "../Shared/YubiOwner.lean")
run_cmd SharedProofCommands.check "YubiMarks.lean" (include_str "../Shared/YubiMarks.lean")
run_cmd SharedProofCommands.check "YubiPress.lean" (include_str "../Shared/YubiPress.lean")
run_cmd SharedProofCommands.check "YubiNetwork.lean" (include_str "../Shared/YubiNetwork.lean")

namespace Yubikey
open Tamarin.Semantics Counter

theorem one_count_foreach_login_proof : one_count_foreach_login := by
  intro tr adm θ _ p _ k _ x _ t login
  obtain ⟨ex,valid,rfl⟩ := adm.1
  exact correspondence (ex := ex) (p := cls p) (k := cls k) (t := cls x) valid adm.2 login

theorem injective_correspondance_proof : injective_correspondance := by
  intro tr adm θ _ p _ k _ x _ t login
  obtain ⟨ex,valid,rfl⟩ := adm.1
  exact ⟨correspondence (ex := ex) (p := cls p) (k := cls k) (t := cls x) valid adm.2 login,
    fun _ other => unique (ex := ex) (p := cls p) (k := cls k) (a := cls x) valid adm.2 other login⟩

#tamarin_check_axioms one_count_foreach_login_proof
#tamarin_check_axioms injective_correspondance_proof

end Yubikey
