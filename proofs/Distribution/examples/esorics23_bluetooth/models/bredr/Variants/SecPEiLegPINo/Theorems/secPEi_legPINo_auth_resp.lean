import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecPEiLegPINo.BluetoothBredrSecPEiLegPINoAttackProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_SecPEiLegPINo.secPEi_legPINo_auth_resp` of `examples/esorics23-bluetooth/models/bredr+SecPEiLegPINo.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecPEiLegPINo.secPEi_legPINo_auth_resp.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_SecPEiLegPINo.deep _root_.BluetoothClassicPairing_SecPEiLegPINo.secPEi_legPINo_auth_resp.deep :=
  BluetoothClassicPairing_SecPEiLegPINo.secPEi_legPINo_auth_resp_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecPEiLegPINo.secPEi_legPINo_auth_resp.fails via BluetoothClassicPairing_SecPEiLegPINo.secPEi_legPINo_auth_resp_refutation
