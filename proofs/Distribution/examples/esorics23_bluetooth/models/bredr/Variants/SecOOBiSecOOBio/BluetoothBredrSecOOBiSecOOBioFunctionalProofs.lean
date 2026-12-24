import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecOOBiSecOOBio.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothClassicPairing_SecOOBiSecOOBio

/-- The chosen modes cannot produce the required ResponderFinishedSecPairing event. -/
theorem secOOBi_secOOBio_functional_refutation : ¬ secOOBi_secOOBio_functional :=
  Bluetooth.Functionality.incompatible deep secOOBi_secOOBio_functional.deep
    [ "ResponderFinishedSecPairing",
      "RespEndedDHKeyCheck",
      "RespEndedStep2",
      "RespDoneSecOOBexchange",
      "RespWaitOOBOutput",
      "RespWaitOOBInput",
      "InitOOBchannel",
      "InitWaitOOBOutput",
      "InitWaitOOBInout" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothClassicPairing_SecOOBiSecOOBio
