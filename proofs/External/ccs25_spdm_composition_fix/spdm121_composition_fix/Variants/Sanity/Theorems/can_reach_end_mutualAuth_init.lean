import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.Sanity.Handshake
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `composition_spdm_fix_sanity.can_reach_end_mutualAuth_init` of `corpus-large/ccs25-spdm-composition-fix/spdm121_composition_fix+Sanity.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.ccs25_spdm_composition_fix.spdm121_composition_fix_Sanity.can_reach_end_mutualAuth_init.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.composition_spdm_fix_sanity.deep _root_.composition_spdm_fix_sanity.can_reach_end_mutualAuth_init.deep :=
  composition_spdm_fix_sanity.Replay.At56.can_reach_end_mutualAuth_init.proof
#semantics_holds_axioms TamarinProofs.Large.ccs25_spdm_composition_fix.spdm121_composition_fix_Sanity.can_reach_end_mutualAuth_init.holds via composition_spdm_fix_sanity.Replay.At56.can_reach_end_mutualAuth_init.proof
