import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.LegPINiLegPINo.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_LegPINiLegPINo.legPINi_legPINo_auth_resp` of `examples/esorics23-bluetooth/models/bredr+LegPINiLegPINo.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_LegPINiLegPINo.legPINi_legPINo_auth_resp.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_LegPINiLegPINo.deep _root_.BluetoothClassicPairing_LegPINiLegPINo.legPINi_legPINo_auth_resp.deep :=
  BluetoothClassicPairing_LegPINiLegPINo.legPINi_legPINo_auth_resp_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_LegPINiLegPINo.legPINi_legPINo_auth_resp.fails via BluetoothClassicPairing_LegPINiLegPINo.legPINi_legPINo_auth_resp_refutation
