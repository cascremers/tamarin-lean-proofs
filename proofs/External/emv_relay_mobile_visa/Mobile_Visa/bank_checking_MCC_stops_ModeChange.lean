import External.emv_relay_mobile_visa.Mobile_Visa.BankCryptograms

namespace Mobile_Visa_EMV_with_MagicBytes.bank_checking_MCC_stops_ModeChange
open Tamarin.Semantics CorpusLarge.Visa BankCryptograms
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem proof : Mobile_Visa_EMV_with_MagicBytes.bank_checking_MCC_stops_ModeChange := by
  intro tr adm θ _ pan _ amount _ mode _ mcc _ t seen
  obtain ⟨ex,valid,rfl⟩ := adm.1
  by_cases leak : Compromised ex
  · exact Or.inr leak
  apply Or.inl
  change ex.trace.actionOccursAt (row "Bank_Got_checkMCC" [cls pan,cls amount,cls mode,cls mcc]) t at seen
  obtain ⟨ep,he,σ,i,fire,rfl,same⟩ := Execution.fired_of_action valid seen
  change ep ∈ [(R[31],R[31].actions[4])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨j,before,_,event⟩ := authenticated adm valid fire (List.getElem_mem (n := 0) (by decide)) (List.getElem_mem (n := 1) (by decide))
    (List.getElem_mem (n := 1) (by decide)) leak
  have a := congrArg (fun f : GFact FV PV E => f.args) same
  have e0 : cls (fr σ "PAN") = cls pan := Option.some.inj (col a 0)
  have e1 : cls (v σ "cardValue") = cls amount := Option.some.inj (col a 1)
  have e2 : cls (v σ "format") = cls mode := Option.some.inj (col a 2)
  rw [e0,e1,e2] at event
  exact ⟨j,event,before⟩

#tamarin_check_axioms proof
end Mobile_Visa_EMV_with_MagicBytes.bank_checking_MCC_stops_ModeChange
