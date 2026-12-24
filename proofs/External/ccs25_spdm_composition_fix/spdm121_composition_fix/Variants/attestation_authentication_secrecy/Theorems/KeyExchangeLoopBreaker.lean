import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.Options
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `composition_spdm_fix.KeyExchangeLoopBreaker` of `corpus-large/ccs25-spdm-composition-fix/spdm121_composition_fix+attestation+authentication+secrecy.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.ccs25_spdm_composition_fix.spdm121_composition_fix_attestation_authentication_secrecy.KeyExchangeLoopBreaker.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.composition_spdm_fix.deep _root_.composition_spdm_fix.KeyExchangeLoopBreaker.deep :=
  composition_spdm_fix.Options.KeyExchangeLoopBreaker.proof
#semantics_holds_axioms TamarinProofs.Large.ccs25_spdm_composition_fix.spdm121_composition_fix_attestation_authentication_secrecy.KeyExchangeLoopBreaker.holds via composition_spdm_fix.Options.KeyExchangeLoopBreaker.proof
