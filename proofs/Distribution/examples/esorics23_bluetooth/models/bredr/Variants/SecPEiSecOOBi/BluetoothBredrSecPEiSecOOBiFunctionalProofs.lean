import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecPEiSecOOBi.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothClassicPairing_SecPEiSecOOBi

/-- The chosen modes cannot produce the required ResponderFinishedSecPairing event. -/
theorem secPEi_secOOBi_functional_refutation : ¬ secPEi_secOOBi_functional :=
  Bluetooth.Functionality.incompatible deep secPEi_secOOBi_functional.deep
    [ "ResponderFinishedSecPairing",
      "RespEndedDHKeyCheck",
      "RespEndedStep2",
      "RespDoneSecOOBexchange",
      "RespWaitOOBOutput",
      "InitOOBchannel" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothClassicPairing_SecPEiSecOOBi
