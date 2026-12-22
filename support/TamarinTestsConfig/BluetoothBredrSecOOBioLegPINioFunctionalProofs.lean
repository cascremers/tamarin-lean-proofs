import TamarinTestsConfig.BluetoothBredrSecOOBioLegPINio
import TamarinTestsConfig.BluetoothFunctionalityProofs

namespace BluetoothClassicPairing_SecOOBioLegPINio

/-- The chosen modes cannot produce the required InitiatorFinishedSecPairing event. -/
theorem secOOBio_legPINio_functional_refutation : ¬ secOOBio_legPINio_functional :=
  Bluetooth.Functionality.incompatible deep secOOBio_legPINio_functional.deep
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

end BluetoothClassicPairing_SecOOBioLegPINio
