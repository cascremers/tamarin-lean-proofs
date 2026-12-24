import TamarinTestsConfig.BluetoothBleSecOOBioLegJW
import TamarinTestsConfig.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_SecOOBioLegJW

/-- The chosen modes cannot produce the required InitiatorFinishedSecPairing event. -/
theorem secOOBio_legJW_functional_refutation : ¬ secOOBio_legJW_functional :=
  Bluetooth.Functionality.incompatible deep secOOBio_legJW_functional.deep
    [ "InitiatorFinishedSecPairing",
      "InitSecExpectKeysize",
      "InitEndedDHKeyCheck",
      "InitSendDHKeyCheck",
      "InitEndedStep2",
      "InitSecOOBSendRandom",
      "InitDoneSecOOBexchange",
      "InitWaitOOBOutput",
      "InitWaitOOBInput",
      "RespOOBchannel" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_SecOOBioLegJW
