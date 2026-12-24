import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecOOBioSecJW.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothClassicPairing_SecOOBioSecJW

/-- The chosen modes cannot produce the required InitiatorFinishedSecPairing event. -/
theorem secOOBio_secJW_functional_refutation : ¬ secOOBio_secJW_functional :=
  Bluetooth.Functionality.incompatible deep secOOBio_secJW_functional.deep
    [ "InitiatorFinishedSecPairing",
      "InitEndedDHKeyCheck",
      "InitSendDHKeyCheck",
      "InitEndedStep2",
      "InitSecOOBSendRandom",
      "InitDoneSecOOBexchange",
      "InitWaitOOBOutput",
      "InitWaitOOBInput",
      "RespOOBchannel" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothClassicPairing_SecOOBioSecJW
