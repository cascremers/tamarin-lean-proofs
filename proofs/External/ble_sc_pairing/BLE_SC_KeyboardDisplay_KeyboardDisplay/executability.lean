import External.ble_sc_pairing.BLE_SC_KeyboardDisplay_KeyboardDisplay.NumericComparison

namespace BLE_SC_JW_NC_PE_OOB.executability
open Tamarin.Semantics GroundExecution NumericComparison

set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

private theorem noInitD_OOBFlag1 {t : Rat} : ¬ (actionsTrace witness).actionOccursAt
    ⟨"InitD_OOBFlag",false,[Msg.cls BLE_SC_JW_NC_PE_OOB.deep.sig.equations (.pub "1".toUTF8)]⟩ t :=
  absentArgs signatureOK rfl witness "InitD_OOBFlag" [.pub "1".toUTF8] (by decide +kernel)

private theorem noResD_OOBFlag1 {t : Rat} : ¬ (actionsTrace witness).actionOccursAt
    ⟨"ResD_OOBFlag",false,[Msg.cls BLE_SC_JW_NC_PE_OOB.deep.sig.equations (.pub "1".toUTF8)]⟩ t :=
  absentArgs signatureOK rfl witness "ResD_OOBFlag" [.pub "1".toUTF8] (by decide +kernel)

private theorem noAFMITMI0 {t : Rat} : ¬ (actionsTrace witness).actionOccursAt
    ⟨"AFMITMI",false,[Msg.cls BLE_SC_JW_NC_PE_OOB.deep.sig.equations (.pub "0".toUTF8)]⟩ t :=
  absentArgs signatureOK rfl witness "AFMITMI" [.pub "0".toUTF8] (by decide +kernel)

private theorem noInitD_IOCapabilityDisplayOnly {t : Rat} : ¬ (actionsTrace witness).actionOccursAt
    ⟨"InitD_IOCapability",false,[Msg.cls BLE_SC_JW_NC_PE_OOB.deep.sig.equations (.pub "DisplayOnly".toUTF8)]⟩ t :=
  absentArgs signatureOK rfl witness "InitD_IOCapability" [.pub "DisplayOnly".toUTF8] (by decide +kernel)

private theorem noInitD_IOCapabilityDisplayYesNo {t : Rat} : ¬ (actionsTrace witness).actionOccursAt
    ⟨"InitD_IOCapability",false,[Msg.cls BLE_SC_JW_NC_PE_OOB.deep.sig.equations (.pub "DisplayYesNo".toUTF8)]⟩ t :=
  absentArgs signatureOK rfl witness "InitD_IOCapability" [.pub "DisplayYesNo".toUTF8] (by decide +kernel)

private theorem noResD_IOCapabilityKeyboardOnly {t : Rat} : ¬ (actionsTrace witness).actionOccursAt
    ⟨"ResD_IOCapability",false,[Msg.cls BLE_SC_JW_NC_PE_OOB.deep.sig.equations (.pub "KeyboardOnly".toUTF8)]⟩ t :=
  absentArgs signatureOK rfl witness "ResD_IOCapability" [.pub "KeyboardOnly".toUTF8] (by decide +kernel)

private theorem noInitD_IOCapabilityKeyboardOnly {t : Rat} : ¬ (actionsTrace witness).actionOccursAt
    ⟨"InitD_IOCapability",false,[Msg.cls BLE_SC_JW_NC_PE_OOB.deep.sig.equations (.pub "KeyboardOnly".toUTF8)]⟩ t :=
  absentArgs signatureOK rfl witness "InitD_IOCapability" [.pub "KeyboardOnly".toUTF8] (by decide +kernel)

private theorem noResD_IOCapabilityDisplayOnly {t : Rat} : ¬ (actionsTrace witness).actionOccursAt
    ⟨"ResD_IOCapability",false,[Msg.cls BLE_SC_JW_NC_PE_OOB.deep.sig.equations (.pub "DisplayOnly".toUTF8)]⟩ t :=
  absentArgs signatureOK rfl witness "ResD_IOCapability" [.pub "DisplayOnly".toUTF8] (by decide +kernel)

theorem proof : BLE_SC_JW_NC_PE_OOB.executability := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨68, 65, hasAction_sound (i := 67) (rep := rep) («as» := witness) (name := "FinishedInit") (args := []) (by decide +kernel), hasAction_sound (i := 64) (rep := rep) («as» := witness) (name := "FinishedRes") (args := []) (by decide +kernel)⟩
  · intro _ _ h
    obtain ⟨seen, _⟩ := h
    exact (noInitD_OOBFlag1 seen).elim
  · intro _ _ h
    obtain ⟨_, seen⟩ := h
    exact (noResD_OOBFlag1 seen).elim
  · intro _ _ h
    obtain ⟨seen, _⟩ := h
    exact (noInitD_OOBFlag1 seen).elim
  · intro _ _ _ _ h
    obtain ⟨_, ⟨_, ⟨seen, _⟩⟩⟩ := h
    exact (noAFMITMI0 seen).elim
  · intro _ _ _ _  _
    exact ⟨61, 60, hasAction_sound (i := 60) (rep := rep) («as» := witness) (name := "InitDNC") (args := []) (by decide +kernel), hasAction_sound (i := 59) (rep := rep) («as» := witness) (name := "ResDNC") (args := []) (by decide +kernel)⟩
  · intro _ _ _ _  _
    exact ⟨61, 60, hasAction_sound (i := 60) (rep := rep) («as» := witness) (name := "InitDNC") (args := []) (by decide +kernel), hasAction_sound (i := 59) (rep := rep) («as» := witness) (name := "ResDNC") (args := []) (by decide +kernel)⟩
  · intro _ _ _ _  _
    exact ⟨61, 60, hasAction_sound (i := 60) (rep := rep) («as» := witness) (name := "InitDNC") (args := []) (by decide +kernel), hasAction_sound (i := 59) (rep := rep) («as» := witness) (name := "ResDNC") (args := []) (by decide +kernel)⟩
  · intro _ _ _ _  _
    exact ⟨61, 60, hasAction_sound (i := 60) (rep := rep) («as» := witness) (name := "InitDNC") (args := []) (by decide +kernel), hasAction_sound (i := 59) (rep := rep) («as» := witness) (name := "ResDNC") (args := []) (by decide +kernel)⟩
  · intro _ _ _ _  _
    exact ⟨61, 60, hasAction_sound (i := 60) (rep := rep) («as» := witness) (name := "InitDNC") (args := []) (by decide +kernel), hasAction_sound (i := 59) (rep := rep) («as» := witness) (name := "ResDNC") (args := []) (by decide +kernel)⟩
  · intro _ _ _ _  _
    exact ⟨61, 60, hasAction_sound (i := 60) (rep := rep) («as» := witness) (name := "InitDNC") (args := []) (by decide +kernel), hasAction_sound (i := 59) (rep := rep) («as» := witness) (name := "ResDNC") (args := []) (by decide +kernel)⟩
  · intro _ _ _ _  _
    exact ⟨61, 60, hasAction_sound (i := 60) (rep := rep) («as» := witness) (name := "InitDNC") (args := []) (by decide +kernel), hasAction_sound (i := 59) (rep := rep) («as» := witness) (name := "ResDNC") (args := []) (by decide +kernel)⟩
  · intro _ _ _ _  _
    exact ⟨61, 60, hasAction_sound (i := 60) (rep := rep) («as» := witness) (name := "InitDNC") (args := []) (by decide +kernel), hasAction_sound (i := 59) (rep := rep) («as» := witness) (name := "ResDNC") (args := []) (by decide +kernel)⟩
  · intro _ _ _ _  _
    exact ⟨61, 60, hasAction_sound (i := 60) (rep := rep) («as» := witness) (name := "InitDNC") (args := []) (by decide +kernel), hasAction_sound (i := 59) (rep := rep) («as» := witness) (name := "ResDNC") (args := []) (by decide +kernel)⟩
  · intro _ _ _ _  _
    exact ⟨61, 60, hasAction_sound (i := 60) (rep := rep) («as» := witness) (name := "InitDNC") (args := []) (by decide +kernel), hasAction_sound (i := 59) (rep := rep) («as» := witness) (name := "ResDNC") (args := []) (by decide +kernel)⟩
  · intro _ _ _ _  _
    exact ⟨61, 60, hasAction_sound (i := 60) (rep := rep) («as» := witness) (name := "InitDNC") (args := []) (by decide +kernel), hasAction_sound (i := 59) (rep := rep) («as» := witness) (name := "ResDNC") (args := []) (by decide +kernel)⟩
  · intro _ _ _ _  _
    exact ⟨61, 60, hasAction_sound (i := 60) (rep := rep) («as» := witness) (name := "InitDNC") (args := []) (by decide +kernel), hasAction_sound (i := 59) (rep := rep) («as» := witness) (name := "ResDNC") (args := []) (by decide +kernel)⟩
  · intro _ _ _ _ h
    obtain ⟨seen, ⟨_, ⟨_, ⟨_, ⟨_, _⟩⟩⟩⟩⟩ := h
    exact (noInitD_IOCapabilityDisplayOnly seen).elim
  · intro _ _ _ _ h
    obtain ⟨seen, ⟨_, ⟨_, ⟨_, ⟨_, _⟩⟩⟩⟩⟩ := h
    exact (noInitD_IOCapabilityDisplayOnly seen).elim
  · intro _ _ _ _ h
    obtain ⟨seen, ⟨_, ⟨_, ⟨_, ⟨_, _⟩⟩⟩⟩⟩ := h
    exact (noInitD_IOCapabilityDisplayOnly seen).elim
  · intro _ _ _ _ h
    obtain ⟨seen, ⟨_, ⟨_, ⟨_, ⟨_, _⟩⟩⟩⟩⟩ := h
    exact (noInitD_IOCapabilityDisplayYesNo seen).elim
  · intro _ _ _ _ h
    obtain ⟨seen, ⟨_, ⟨_, ⟨_, ⟨_, _⟩⟩⟩⟩⟩ := h
    exact (noInitD_IOCapabilityDisplayYesNo seen).elim
  · intro _ _ _ _ h
    obtain ⟨seen, ⟨_, ⟨_, ⟨_, ⟨_, _⟩⟩⟩⟩⟩ := h
    exact (noInitD_IOCapabilityDisplayYesNo seen).elim
  · intro _ _ _ _ h
    obtain ⟨_, ⟨seen, ⟨_, ⟨_, ⟨_, _⟩⟩⟩⟩⟩ := h
    exact (noResD_IOCapabilityKeyboardOnly seen).elim
  · intro _ _ _ _ h
    obtain ⟨_, ⟨seen, ⟨_, ⟨_, ⟨_, _⟩⟩⟩⟩⟩ := h
    exact (noResD_IOCapabilityKeyboardOnly seen).elim
  · intro _ _ _ _ h
    obtain ⟨_, ⟨seen, ⟨_, ⟨_, ⟨_, _⟩⟩⟩⟩⟩ := h
    exact (noResD_IOCapabilityKeyboardOnly seen).elim
  · intro _ _ _ _ h
    obtain ⟨seen, ⟨_, ⟨_, ⟨_, ⟨_, _⟩⟩⟩⟩⟩ := h
    exact (noInitD_IOCapabilityDisplayOnly seen).elim
  · intro _ _ _ _ h
    obtain ⟨seen, ⟨_, ⟨_, ⟨_, ⟨_, _⟩⟩⟩⟩⟩ := h
    exact (noInitD_IOCapabilityDisplayOnly seen).elim
  · intro _ _ _ _ h
    obtain ⟨seen, ⟨_, ⟨_, ⟨_, ⟨_, _⟩⟩⟩⟩⟩ := h
    exact (noInitD_IOCapabilityDisplayOnly seen).elim
  · intro _ _ _ _ h
    obtain ⟨seen, ⟨_, ⟨_, ⟨_, ⟨_, _⟩⟩⟩⟩⟩ := h
    exact (noInitD_IOCapabilityKeyboardOnly seen).elim
  · intro _ _ _ _ h
    obtain ⟨seen, ⟨_, ⟨_, ⟨_, ⟨_, _⟩⟩⟩⟩⟩ := h
    exact (noInitD_IOCapabilityKeyboardOnly seen).elim
  · intro _ _ _ _ h
    obtain ⟨seen, ⟨_, ⟨_, ⟨_, ⟨_, _⟩⟩⟩⟩⟩ := h
    exact (noInitD_IOCapabilityKeyboardOnly seen).elim
  · intro _ _ _ _ h
    obtain ⟨_, ⟨seen, ⟨_, ⟨_, ⟨_, _⟩⟩⟩⟩⟩ := h
    exact (noResD_IOCapabilityDisplayOnly seen).elim
  · intro _ _ _ _ h
    obtain ⟨_, ⟨seen, ⟨_, ⟨_, ⟨_, _⟩⟩⟩⟩⟩ := h
    exact (noResD_IOCapabilityDisplayOnly seen).elim
  · intro _ _ _ _ h
    obtain ⟨_, ⟨seen, ⟨_, ⟨_, ⟨_, _⟩⟩⟩⟩⟩ := h
    exact (noResD_IOCapabilityDisplayOnly seen).elim
  · intro _ _ _ _ h
    obtain ⟨seen, ⟨_, ⟨_, ⟨_, ⟨_, _⟩⟩⟩⟩⟩ := h
    exact (noInitD_IOCapabilityKeyboardOnly seen).elim
  · intro _ _ _ _ h
    obtain ⟨seen, ⟨_, ⟨_, ⟨_, ⟨_, _⟩⟩⟩⟩⟩ := h
    exact (noInitD_IOCapabilityKeyboardOnly seen).elim
  · intro _ _ _ _ h
    obtain ⟨seen, ⟨_, ⟨_, ⟨_, ⟨_, _⟩⟩⟩⟩⟩ := h
    exact (noInitD_IOCapabilityKeyboardOnly seen).elim
  · intro _ _ _ _ h
    obtain ⟨seen, ⟨_, ⟨_, ⟨_, ⟨_, _⟩⟩⟩⟩⟩ := h
    exact (noInitD_IOCapabilityKeyboardOnly seen).elim
  · intro _ _ _ _ h
    obtain ⟨seen, ⟨_, ⟨_, ⟨_, ⟨_, _⟩⟩⟩⟩⟩ := h
    exact (noInitD_IOCapabilityKeyboardOnly seen).elim
  · intro _ _ _ _ h
    obtain ⟨seen, ⟨_, ⟨_, ⟨_, ⟨_, _⟩⟩⟩⟩⟩ := h
    exact (noInitD_IOCapabilityKeyboardOnly seen).elim
  · intro _ _ _ _ h
    obtain ⟨seen, ⟨_, ⟨_, ⟨_, ⟨_, _⟩⟩⟩⟩⟩ := h
    exact (noInitD_IOCapabilityKeyboardOnly seen).elim
  · intro _ _ _ _ h
    obtain ⟨seen, ⟨_, ⟨_, ⟨_, ⟨_, _⟩⟩⟩⟩⟩ := h
    exact (noInitD_IOCapabilityKeyboardOnly seen).elim
  · intro _ _ _ _ h
    obtain ⟨seen, ⟨_, ⟨_, ⟨_, ⟨_, _⟩⟩⟩⟩⟩ := h
    exact (noInitD_IOCapabilityKeyboardOnly seen).elim

#tamarin_check_axioms proof
end BLE_SC_JW_NC_PE_OOB.executability
