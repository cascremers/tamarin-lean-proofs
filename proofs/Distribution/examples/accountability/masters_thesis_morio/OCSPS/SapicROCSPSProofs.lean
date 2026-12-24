/-
  Design document §14 item 31 (D120), §16 (D70): `acc_blamed_inj` and `acc_blamed_min` of
  `examples/accountability/masters-thesis-morio/OCSPS.spthy`, without hypotheses.

  These are trace lemmas into which Tamarin translates an `accounts for` lemma: `acc_blamed_inj`
  is `⊤`, and `acc_blamed_min` asks for no `x.1` with `x.1 = x` and `x ≠ x.1`; both hold in every
  trace.
-/
import Distribution.examples.accountability.masters_thesis_morio.OCSPS.Theory

open DY Tamarin

namespace OCSPS

theorem acc_blamed_inj_proof : acc_blamed_inj := fun _ _ _ _ => trivial

theorem acc_blamed_min_proof : acc_blamed_min := by
  intro _ _ _ _ _ _ _ _ _ _ ⟨_, _, _, _, _, _, e, hne⟩
  exact hne e.symm

end OCSPS
