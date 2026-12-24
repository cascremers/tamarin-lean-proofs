/- Proofs about `Google2Step_EA.spthy` read with `-D=infallible`
(`examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/AuthenticationProtocols/Google2Step_EA+infallible.spthy`,
design decision D414).

The flag `infallible` adds only restrictions: the configuration has the rules and the signature of
the file, and it admits only traces that the file admits. So an all-traces lemma that holds of the
file holds here too (`Tamarin.Semantics.Holds.of_restrictions_sublist`). Each proof takes the file's
theorem in Tamarin's semantics (`Generated.SemanticResults`), and Lean checks that the rules and the
signature are the file's (`rfl`), that the file's restrictions are among the configuration's, in
their order (`restrictions_sublist`), and that the lemma is an all-traces lemma (`rfl`). -/
import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.Google2Step_EA.Variants.infallible.Theory
import Generated.SemanticResults.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.Google2Step_EA.Proofs
import Tamarin.Proofs.Restrictions

namespace Google2Step_EA_infallible

/-- **`device_authentication`**: the file's proof (`Distribution/examples/thesis_LaraSchmid_evoting/chapter5_HumanErrors/AuthenticationProtocols/Google2Step_EA/Proofs.lean`). -/
theorem device_authentication_of_file : device_authentication :=
  Google2Step_EA.device_authentication.holds.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

/-- **`entity_authentication`**: the file's proof (`Distribution/examples/thesis_LaraSchmid_evoting/chapter5_HumanErrors/AuthenticationProtocols/Google2Step_EA/Proofs.lean`). -/
theorem entity_authentication_of_file : entity_authentication :=
  Google2Step_EA.entity_authentication.holds.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

end Google2Step_EA_infallible
