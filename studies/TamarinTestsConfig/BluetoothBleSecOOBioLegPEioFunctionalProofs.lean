import TamarinTestsConfig.BluetoothBleSecOOBioLegPEio
import TamarinTestsConfig.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_SecOOBioLegPEio

/-- The chosen modes cannot produce the required ResponderFinishedLegPairing event. -/
theorem secOOBio_legPEio_functional_refutation : ¬ secOOBio_legPEio_functional :=
  Bluetooth.Functionality.incompatible deep secOOBio_legPEio_functional.deep
    [ "ResponderFinishedLegPairing",
      "RespExpectKeysize",
      "RespSentRandom",
      "RespSentConfirm",
      "RespDoLegPairing",
      "RespUserProceed" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_SecOOBioLegPEio
