import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegOOBLegPEio.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_LegOOBLegPEio

/-- The chosen modes cannot produce the required ResponderFinishedLegPairing event. -/
theorem legOOB_legPEio_functional_refutation : ¬ legOOB_legPEio_functional :=
  Bluetooth.Functionality.incompatible deep legOOB_legPEio_functional.deep
    [ "ResponderFinishedLegPairing",
      "RespExpectKeysize",
      "RespSentRandom",
      "RespSentConfirm",
      "RespDoLegPairing",
      "RespUserProceed" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_LegOOBLegPEio
