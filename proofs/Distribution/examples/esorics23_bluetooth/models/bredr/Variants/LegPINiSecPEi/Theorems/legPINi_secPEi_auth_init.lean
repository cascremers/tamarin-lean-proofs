import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.LegPINiSecPEi.BluetoothBredrLegPINiSecPEiAttackProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothClassicPairing_LegPINiSecPEi.legPINi_secPEi_auth_init` of `examples/esorics23-bluetooth/models/bredr+LegPINiSecPEi.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_LegPINiSecPEi.legPINi_secPEi_auth_init.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_LegPINiSecPEi.deep _root_.BluetoothClassicPairing_LegPINiSecPEi.legPINi_secPEi_auth_init.deep :=
  BluetoothClassicPairing_LegPINiSecPEi.legPINi_secPEi_auth_init_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_LegPINiSecPEi.legPINi_secPEi_auth_init.fails via BluetoothClassicPairing_LegPINiSecPEi.legPINi_secPEi_auth_init_refutation
