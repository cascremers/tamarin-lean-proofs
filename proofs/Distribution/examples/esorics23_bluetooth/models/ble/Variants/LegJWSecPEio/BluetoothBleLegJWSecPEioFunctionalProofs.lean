import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegJWSecPEio.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_LegJWSecPEio

/-- The chosen modes cannot produce the required ResponderFinishedSecPairing event. -/
theorem legJW_secPEio_functional_refutation : ¬ legJW_secPEio_functional :=
  Bluetooth.Functionality.incompatible deep legJW_secPEio_functional.deep
    [ "ResponderFinishedSecPairing",
      "RespSecExpectKeysize",
      "RespEndedDHKeyCheck",
      "RespEndedStep2",
      "RespSecPESendConfirm2",
      "RespSecPEEndPart1",
      "RespSecPESendConfirm1",
      "RespUserProceed" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_LegJWSecPEio
