import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecJWSecOOBi.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_SecJWSecOOBi

/-- The chosen modes cannot produce the required ResponderFinishedSecPairing event. -/
theorem secJW_secOOBi_functional_refutation : ¬ secJW_secOOBi_functional :=
  Bluetooth.Functionality.incompatible deep secJW_secOOBi_functional.deep
    [ "ResponderFinishedSecPairing",
      "RespSecExpectKeysize",
      "RespEndedDHKeyCheck",
      "RespEndedStep2",
      "RespDoneSecOOBexchange",
      "RespWaitOOBOutput",
      "InitOOBchannel" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_SecJWSecOOBi
