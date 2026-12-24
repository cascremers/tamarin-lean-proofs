/- Proofs about `RYY.spthy` read with `-D=attack` `-D=executable` `-D=secure`
(`examples/sp14/RYY+attack+executable+secure.spthy`,
design decisions D414, D415).

An all-traces lemma that holds of a theory holds of every theory with the same rules and signature
whose restrictions include the first theory's (`Tamarin.Semantics.Holds.of_restrictions_sublist`).
A proof here takes the theorem in Tamarin's semantics (`Generated.SemanticResults`) of another corpus
file with this protocol, and Lean checks that the rules and the signature are that file's (`rfl`),
that its restrictions are among the configuration's, in their order (`restrictions_sublist`), and
that the lemma is an all-traces lemma (`rfl`). -/
import Distribution.examples.sp14.RYY.Variants.attack_executable_secure.Theory
import Generated.SemanticResults.Distribution.examples.ake.bilinear.RYY.Proofs
import Tamarin.Proofs.Restrictions

namespace RYY_attack_executable_secure

/-- **`key_secrecy_WPFS`**: the proof for `examples/ake/bilinear/RYY.spthy`, which has the same rules and signature
    (`Distribution/examples/ake/bilinear/RYY/Proofs.lean`). -/
theorem key_secrecy_WPFS_of_same_rules : key_secrecy_WPFS :=
  RYY.key_secrecy_WPFS.holds.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

end RYY_attack_executable_secure
