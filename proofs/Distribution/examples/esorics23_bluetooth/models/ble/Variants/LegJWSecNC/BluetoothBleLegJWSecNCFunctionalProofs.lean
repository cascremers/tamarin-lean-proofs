import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegJWSecNC.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_LegJWSecNC

/-- The chosen modes cannot produce the required ResponderFinishedSecPairing event. -/
theorem legJW_secNC_functional_refutation : ¬ legJW_secNC_functional :=
  Bluetooth.Functionality.incompatible deep legJW_secNC_functional.deep
    [ "ResponderFinishedSecPairing",
      "RespSecExpectKeysize",
      "RespEndedDHKeyCheck",
      "RespEndedStep2",
      "RespUserProceed" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_LegJWSecNC
