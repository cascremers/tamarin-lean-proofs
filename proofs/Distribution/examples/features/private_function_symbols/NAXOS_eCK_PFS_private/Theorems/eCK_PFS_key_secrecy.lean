import Distribution.examples.features.private_function_symbols.NAXOS_eCK_PFS_private.Replay.eCK_PFS_key_secrecy
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `NAXOS_eCK.eCK_PFS_key_secrecy` of `examples/features/private_function_symbols/NAXOS_eCK_PFS_private.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.private_function_symbols.NAXOS_eCK_PFS_private.eCK_PFS_key_secrecy.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.NAXOS_eCK.deep _root_.NAXOS_eCK.eCK_PFS_key_secrecy.deep :=
  NAXOS_eCK.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.private_function_symbols.NAXOS_eCK_PFS_private.eCK_PFS_key_secrecy.fails via NAXOS_eCK.Replay.refutation
