import Distribution.examples.sapic.export.SSH.ssh_with_one_forwarding.SapicBigSshOneFwdProofs
import Distribution.examples.sapic.export.SSH.ssh_with_one_forwarding.Correspondence
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.sapic.export.SSH.ssh_with_one_forwarding.SapicBigSshOneFwdProofs` as statements of Tamarin's trace semantics (D402). -/

/-- `SSH.injPS` of `examples/sapic/export/SSH/ssh-with-one-forwarding.spthy` holds in Tamarin's trace semantics. -/
theorem SSH.injPS.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV SSH.deep SSH.injPS.deep :=
  SSH.injPS.semantics_iff.2 SSH.injPS_proof
#semantics_holds_axioms SSH.injPS.holds via SSH.injPS_proof
