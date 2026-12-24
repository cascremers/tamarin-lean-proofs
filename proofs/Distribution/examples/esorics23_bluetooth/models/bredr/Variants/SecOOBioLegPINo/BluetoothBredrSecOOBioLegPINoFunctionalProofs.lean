import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecOOBioLegPINo.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothClassicPairing_SecOOBioLegPINo

/-- The chosen modes cannot produce the required InitiatorFinishedSecPairing event. -/
theorem secOOBio_legPINo_functional_refutation : ¬ secOOBio_legPINo_functional :=
  Bluetooth.Functionality.incompatible deep secOOBio_legPINo_functional.deep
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

end BluetoothClassicPairing_SecOOBioLegPINo
