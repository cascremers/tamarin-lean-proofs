import TamarinTestsConfig.BluetoothBleSecOOBiSecPEi
import TamarinTestsConfig.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_SecOOBiSecPEi

/-- The chosen modes cannot produce the required ResponderFinishedSecPairing event. -/
theorem secOOBi_secPEi_functional_refutation : ¬ secOOBi_secPEi_functional :=
  Bluetooth.Functionality.incompatible deep secOOBi_secPEi_functional.deep
    [ "ResponderFinishedSecPairing",
      "RespSecExpectKeysize",
      "RespEndedDHKeyCheck",
      "RespEndedStep2",
      "RespSecPESendConfirm2",
      "RespSecPEEndPart1",
      "RespSecPESendConfirm1",
      "RespUserProceed" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_SecOOBiSecPEi
