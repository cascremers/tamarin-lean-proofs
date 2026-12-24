import TamarinTestsConfig.BluetoothBleSecOOBioSecPEio
import TamarinTestsConfig.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_SecOOBioSecPEio

/-- The chosen modes cannot produce the required ResponderFinishedSecPairing event. -/
theorem secOOBio_secPEio_functional_refutation : ¬ secOOBio_secPEio_functional :=
  Bluetooth.Functionality.incompatible deep secOOBio_secPEio_functional.deep
    [ "ResponderFinishedSecPairing",
      "RespSecExpectKeysize",
      "RespEndedDHKeyCheck",
      "RespEndedStep2",
      "RespSecPESendConfirm2",
      "RespSecPEEndPart1",
      "RespSecPESendConfirm1",
      "RespUserProceed" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_SecOOBioSecPEio
