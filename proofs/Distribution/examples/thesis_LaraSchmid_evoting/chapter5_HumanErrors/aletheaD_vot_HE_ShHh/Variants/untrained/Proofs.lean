/- Proofs about `aletheaD_vot_HE_ShHh.spthy` read with `-D=untrained`
(`examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/aletheaD_vot_HE_ShHh+untrained.spthy`,
design decision D414).

The flag `untrained` adds only restrictions: the configuration has the rules and the signature of
the file, and it admits only traces that the file admits. So an all-traces lemma that holds of the
file holds here too (`Tamarin.Semantics.Holds.of_restrictions_sublist`). Each proof takes the file's
theorem in Tamarin's semantics (`Generated.SemanticResults`), and Lean checks that the rules and the
signature are the file's (`rfl`), that the file's restrictions are among the configuration's, in
their order (`restrictions_sublist`), and that the lemma is an all-traces lemma (`rfl`). -/
import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.aletheaD_vot_HE_ShHh.Variants.untrained.Theory
import Generated.SemanticResults.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.aletheaD_vot_HE_ShHh.ThAletheaDVotHEShHhBallotProofs
import Generated.SemanticResults.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.aletheaD_vot_HE_ShHh.ThAletheaDVotHEShHhTallProofs
import Generated.SemanticResults.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.aletheaD_vot_HE_ShHh.ThAletheaDVotHEShHhProofs
import Tamarin.Proofs.Restrictions

namespace aletheaD_vot_HE_ShHh_untrained

/-- **`EligVerif`**: the file's proof (`Distribution/examples/thesis_LaraSchmid_evoting/chapter5_HumanErrors/aletheaD_vot_HE_ShHh/ThAletheaDVotHEShHhBallotProofs.lean`). -/
theorem EligVerif_of_file : EligVerif :=
  aletheaD_vot_HE_ShHh.EligVerif.holds.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

/-- **`Tall_As_Rec_D`**: the file's proof (`Distribution/examples/thesis_LaraSchmid_evoting/chapter5_HumanErrors/aletheaD_vot_HE_ShHh/ThAletheaDVotHEShHhTallProofs.lean`). -/
theorem Tall_As_Rec_D_of_file : Tall_As_Rec_D :=
  aletheaD_vot_HE_ShHh.Tall_As_Rec_D.holds.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

/-- **`ballotsFromVoters_HE`**: the file's proof (`Distribution/examples/thesis_LaraSchmid_evoting/chapter5_HumanErrors/aletheaD_vot_HE_ShHh/ThAletheaDVotHEShHhBallotProofs.lean`). -/
theorem ballotsFromVoters_HE_of_file : ballotsFromVoters_HE :=
  aletheaD_vot_HE_ShHh.ballotsFromVoters_HE.holds.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

/-- **`onlyonce1`**: the file's proof (`Distribution/examples/thesis_LaraSchmid_evoting/chapter5_HumanErrors/aletheaD_vot_HE_ShHh/ThAletheaDVotHEShHhProofs.lean`). -/
theorem onlyonce1_of_file : onlyonce1 :=
  aletheaD_vot_HE_ShHh.onlyonce1.holds.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

/-- **`onlyonce2`**: the file's proof (`Distribution/examples/thesis_LaraSchmid_evoting/chapter5_HumanErrors/aletheaD_vot_HE_ShHh/ThAletheaDVotHEShHhProofs.lean`). -/
theorem onlyonce2_of_file : onlyonce2 :=
  aletheaD_vot_HE_ShHh.onlyonce2.holds.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

/-- **`onlyonce3`**: the file's proof (`Distribution/examples/thesis_LaraSchmid_evoting/chapter5_HumanErrors/aletheaD_vot_HE_ShHh/ThAletheaDVotHEShHhProofs.lean`). -/
theorem onlyonce3_of_file : onlyonce3 :=
  aletheaD_vot_HE_ShHh.onlyonce3.holds.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

/-- **`onlyonce4`**: the file's proof (`Distribution/examples/thesis_LaraSchmid_evoting/chapter5_HumanErrors/aletheaD_vot_HE_ShHh/ThAletheaDVotHEShHhProofs.lean`). -/
theorem onlyonce4_of_file : onlyonce4 :=
  aletheaD_vot_HE_ShHh.onlyonce4.holds.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

/-- **`onlyonce5`**: the file's proof (`Distribution/examples/thesis_LaraSchmid_evoting/chapter5_HumanErrors/aletheaD_vot_HE_ShHh/ThAletheaDVotHEShHhProofs.lean`). -/
theorem onlyonce5_of_file : onlyonce5 :=
  aletheaD_vot_HE_ShHh.onlyonce5.holds.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

/-- **`onlyonce6`**: the file's proof (`Distribution/examples/thesis_LaraSchmid_evoting/chapter5_HumanErrors/aletheaD_vot_HE_ShHh/ThAletheaDVotHEShHhProofs.lean`). -/
theorem onlyonce6_of_file : onlyonce6 :=
  aletheaD_vot_HE_ShHh.onlyonce6.holds.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

/-- **`onlyonce7`**: the file's proof (`Distribution/examples/thesis_LaraSchmid_evoting/chapter5_HumanErrors/aletheaD_vot_HE_ShHh/ThAletheaDVotHEShHhProofs.lean`). -/
theorem onlyonce7_of_file : onlyonce7 :=
  aletheaD_vot_HE_ShHh.onlyonce7.holds.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

/-- **`secretSskD`**: the file's proof (`Distribution/examples/thesis_LaraSchmid_evoting/chapter5_HumanErrors/aletheaD_vot_HE_ShHh/ThAletheaDVotHEShHhBallotProofs.lean`). -/
theorem secretSskD_of_file : secretSskD :=
  aletheaD_vot_HE_ShHh.secretSskD.holds.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl

end aletheaD_vot_HE_ShHh_untrained
