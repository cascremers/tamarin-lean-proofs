import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofs
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothOOBProofs

namespace Bluetooth.Safety
open Tamarin.Semantics Bluetooth.Functionality

/-- The selected modes can prevent a key confirmation even when every
required state has a producer. Use the channel proof at that rule. -/
theorem of_blocked (T : Theory) (missing blocked : List String)
    (no : ∀ {ex : Execution FV PV T.sig.equations}, ex.Valid T.sig T.protocolAndDeductionRules →
      ∀ {i r σ}, Execution.Fired T ex i r σ →
      r ∈ T.protocolAndDeductionRules ++ [freshRule] → r.name ∈ blocked → False)
    (closedSet : closedExcept T missing blocked = true)
    (L : Lemma) (q : L.traceQuantifier = .allTraces) (h : vacuous missing L.formula = true) :
    Holds FV PV T L := by
  unfold Holds
  rw [q]
  rintro tr ⟨⟨ex,v,rfl⟩,_⟩ θ _
  exact sat_of_vacuous (T := T) (possibleExcept closedSet v (no v)) h

end Bluetooth.Safety
