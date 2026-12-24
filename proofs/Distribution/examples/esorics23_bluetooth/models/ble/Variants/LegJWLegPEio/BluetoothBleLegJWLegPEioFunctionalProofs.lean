import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegJWLegPEio.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_LegJWLegPEio

/-- The chosen modes cannot produce the required ResponderFinishedLegPairing event. -/
theorem legJW_legPEio_functional_refutation : ¬ legJW_legPEio_functional :=
  Bluetooth.Functionality.incompatible deep legJW_legPEio_functional.deep
    [ "ResponderFinishedLegPairing",
      "RespExpectKeysize",
      "RespSentRandom",
      "RespSentConfirm",
      "RespDoLegPairing",
      "RespUserProceed" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_LegJWLegPEio
