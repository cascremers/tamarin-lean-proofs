import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecOOBioSecOOBi.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothClassicPairing_SecOOBioSecOOBi

/-- The chosen modes cannot produce the required InitiatorFinishedSecPairing event. -/
theorem secOOBio_secOOBi_functional_refutation : ¬ secOOBio_secOOBi_functional :=
  Bluetooth.Functionality.incompatible deep secOOBio_secOOBi_functional.deep
    [ "InitiatorFinishedSecPairing",
      "InitEndedDHKeyCheck",
      "InitSendDHKeyCheck",
      "InitEndedStep2",
      "InitSecOOBSendRandom",
      "InitDoneSecOOBexchange",
      "InitWaitOOBOutput",
      "InitWaitOOBInput",
      "RespOOBchannel",
      "RespWaitOOBOutput",
      "RespWaitOOBInout" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothClassicPairing_SecOOBioSecOOBi
