import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecJWSecOOBio.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_SecJWSecOOBio

/-- The chosen modes cannot produce the required ResponderFinishedSecPairing event. -/
theorem secJW_secOOBio_functional_refutation : ¬ secJW_secOOBio_functional :=
  Bluetooth.Functionality.incompatible deep secJW_secOOBio_functional.deep
    [ "ResponderFinishedSecPairing",
      "RespSecExpectKeysize",
      "RespEndedDHKeyCheck",
      "RespEndedStep2",
      "RespDoneSecOOBexchange",
      "RespWaitOOBOutput",
      "RespWaitOOBInput",
      "InitOOBchannel" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_SecJWSecOOBio
