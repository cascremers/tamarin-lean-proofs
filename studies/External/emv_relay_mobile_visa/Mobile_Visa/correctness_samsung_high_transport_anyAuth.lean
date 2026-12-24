import External.emv_relay_mobile_visa.Mobile_Visa.Trace
import TamarinDyLean.ProtocolProofs.Coaction

namespace Mobile_Visa_EMV_with_MagicBytes.correctness_samsung_high_transport_anyAuth
open Tamarin.Semantics GroundExecution
private abbrev T := Mobile_Visa_EMV_with_MagicBytes.deep
private abbrev R := T.rules
private abbrev E := T.sig.equations
private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
private abbrev lit (s : String) : Message := .pub s.toUTF8

theorem refutation : ¬ Mobile_Visa_EMV_with_MagicBytes.correctness_samsung_high_transport_anyAuth := by
  rintro ⟨tr,adm,claim⟩
  let names : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨names.subst,fun _ => 0⟩
  obtain ⟨pan,_,pdol,_,auth,_,cardValue,_,mcc,_,i,j,post,handset,_,_,_⟩ := claim θ names.sorted
  obtain ⟨ep,he,σ,fire,same⟩ := T.firing_of_action adm.1 handset
  change ep ∈ [(R[23],R[23].actions[1]),(R[24],R[24].actions[1])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · have eq := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) same)
    exact distinctFreeMessages (lit "apple") (lit "samsung") (by decide) (by decide) (by decide) eq
  · have fields := fire.identify_action "Card_PostGPO" rfl R[24].actions[4] (by rfl) post
    have value := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[2]?) fields)
    have mode := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[3]?) fields)
    change cls (σ ⟨"value",.msg⟩) = cls (lit "High") at value
    change cls (σ ⟨"perceivedAppMode",.msg⟩) = cls (lit "transport") at mode
    have guard := adm.2 Mobile_Visa_EMV_with_MagicBytes.Restr_Card_Responds_To_GPO_EMV_Visa_Samsung_1.deep
      (List.getElem_mem (l := T.restrictions) (n := 1) (by decide)) θ names.sorted
      (σ ⟨"CDCVM_noCDCVM",.msg⟩) (fire.sorted ⟨"CDCVM_noCDCVM",.msg⟩)
      (σ ⟨"perceivedAppMode",.msg⟩) (fire.sorted ⟨"perceivedAppMode",.msg⟩)
      (σ ⟨"value",.msg⟩) (fire.sorted ⟨"value",.msg⟩)
      (σ ⟨"CDCVM_noCDCVM",.msg⟩) (fire.sorted ⟨"CDCVM_noCDCVM",.msg⟩)
      (σ ⟨"perceivedAppMode",.msg⟩) (fire.sorted ⟨"perceivedAppMode",.msg⟩)
      (σ ⟨"value",.msg⟩) (fire.sorted ⟨"value",.msg⟩)
      (σ ⟨"CDCVM_noCDCVM",.msg⟩) (fire.sorted ⟨"CDCVM_noCDCVM",.msg⟩)
      (σ ⟨"perceivedAppMode",.msg⟩) (fire.sorted ⟨"perceivedAppMode",.msg⟩)
      (σ ⟨"value",.msg⟩) (fire.sorted ⟨"value",.msg⟩)
      i (fire.action R[24].actions[5] (List.getElem_mem ..))
    rcases guard with ⟨_,_,zero⟩ | ⟨_,retail,_⟩ | ⟨_,retail,_⟩
    · exact distinctFreeMessages (lit "High") (lit "Zero") (by decide) (by decide) (by decide)
        (value.symm.trans (Msg.cls_eq_iff.mpr zero))
    all_goals
      exact distinctFreeMessages (lit "transport") (lit "nontransport") (by decide) (by decide) (by decide)
        (mode.symm.trans (Msg.cls_eq_iff.mpr retail))

#tamarin_check_axioms refutation
end Mobile_Visa_EMV_with_MagicBytes.correctness_samsung_high_transport_anyAuth
