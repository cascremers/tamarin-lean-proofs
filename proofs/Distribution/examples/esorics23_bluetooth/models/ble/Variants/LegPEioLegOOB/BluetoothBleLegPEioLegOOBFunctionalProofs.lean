import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegPEioLegOOB.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_LegPEioLegOOB

/-- The chosen modes cannot produce the required ResponderFinishedLegPairing event. -/
theorem legPEio_legOOB_functional_refutation : ¬ legPEio_legOOB_functional :=
  Bluetooth.Functionality.incompatible deep legPEio_legOOB_functional.deep
    [ "ResponderFinishedLegPairing",
      "RespExpectKeysize",
      "RespSentRandom",
      "RespSentConfirm",
      "RespDoLegPairing",
      "LegOOBChannel" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_LegPEioLegOOB
