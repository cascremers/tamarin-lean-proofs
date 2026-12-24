import Distribution.examples.csf26_ac.Shared.Csf26KCL07ExecutableProofs
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.csf26_ac.Shared.Csf26KCL07ExecutableProofs` as statements of Tamarin's trace semantics (D402). -/

/-- `KCL07.executable` of `examples/csf26-ac/fast/KCL07.spthy`, `examples/csf26-ac/jcs19-xor-UD/KCL07.spthy` holds in Tamarin's trace semantics. -/
theorem KCL07.executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV KCL07.deep KCL07.executable.deep :=
  KCL07.Replay.executable_proof
#semantics_holds_axioms KCL07.executable.holds via KCL07.Replay.executable_proof
