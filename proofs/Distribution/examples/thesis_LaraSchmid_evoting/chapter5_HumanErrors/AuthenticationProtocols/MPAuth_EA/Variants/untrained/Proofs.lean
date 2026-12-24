/- Proofs about `MPAuth_EA.spthy` read with `-D=untrained`
(`examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/AuthenticationProtocols/MPAuth_EA+untrained.spthy`,
design decision D414).

The flag `untrained` adds only restrictions: the configuration has the rules and the signature of
the file, and it admits only traces that the file admits. So an all-traces lemma that holds of the
file holds here too (`Tamarin.Semantics.Holds.of_restrictions_sublist`). Each proof takes the file's
theorem in Tamarin's semantics (`Generated.SemanticResults`), and Lean checks that the rules and the
signature are the file's (`rfl`), that the file's restrictions are among the configuration's, in
their order (`restrictions_sublist`), and that the lemma is an all-traces lemma (`rfl`). -/
import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.MPAuth_EA.Variants.untrained.Theory
import Generated.SemanticResults.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.MPAuth_EA.Proofs
import Tamarin.Proofs.Restrictions

namespace MPAuth_EA_untrained

/-- **`weak_data_agreement_D_claims_wrt_known_S`**: the file's proof (`Distribution/examples/thesis_LaraSchmid_evoting/chapter5_HumanErrors/AuthenticationProtocols/MPAuth_EA/Proofs.lean`). -/
theorem weak_data_agreement_D_claims_wrt_known_S_of_file : weak_data_agreement_D_claims_wrt_known_S :=
  MPAuth_EA.weak_data_agreement_D_claims_wrt_known_S.holds.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

end MPAuth_EA_untrained
