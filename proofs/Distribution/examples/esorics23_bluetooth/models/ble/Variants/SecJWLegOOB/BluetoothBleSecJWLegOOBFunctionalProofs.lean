import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecJWLegOOB.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_SecJWLegOOB

/-- The chosen modes cannot produce the required ResponderFinishedLegPairing event. -/
theorem secJW_legOOB_functional_refutation : ¬ secJW_legOOB_functional :=
  Bluetooth.Functionality.incompatible deep secJW_legOOB_functional.deep
    [ "ResponderFinishedLegPairing",
      "RespExpectKeysize",
      "RespSentRandom",
      "RespSentConfirm",
      "RespDoLegPairing",
      "LegOOBChannel" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_SecJWLegOOB
