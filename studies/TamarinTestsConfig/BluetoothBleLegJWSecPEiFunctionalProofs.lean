import TamarinTestsConfig.BluetoothBleLegJWSecPEi
import TamarinTestsConfig.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_LegJWSecPEi

/-- The chosen modes cannot produce the required ResponderFinishedSecPairing event. -/
theorem legJW_secPEi_functional_refutation : ¬ legJW_secPEi_functional :=
  Bluetooth.Functionality.incompatible deep legJW_secPEi_functional.deep
    [ "ResponderFinishedSecPairing",
      "RespSecExpectKeysize",
      "RespEndedDHKeyCheck",
      "RespEndedStep2",
      "RespSecPESendConfirm2",
      "RespSecPEEndPart1",
      "RespSecPESendConfirm1",
      "RespUserProceed" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_LegJWSecPEi
