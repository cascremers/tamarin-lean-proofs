import External.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung.CardCryptograms
import External.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung.TerminalRequirements
namespace Visa_PinPlasticAppleSamsung.PlasticCryptogram
open Tamarin.Semantics GroundExecution CardAccounts CardMasterKey CardCryptograms ConstructorOccurrence Exposure
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192

variable {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (adm : T.IsAdmissibleTrace ex.trace)

include valid in
private theorem kind {i r σ owner} (reg : Issued ex owner) (plastic : cls (v owner "DeviceType") = cls (lit "Plastic"))
    (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises) (name : p.name = "PaymentDevice")
    (key : (p.inst E σ).args[4]? = some (cls (fr owner "KM"))) :
    (p.inst E σ).args[0]? = some (cls (lit "Plastic")) := by
  obtain ⟨ρ,other,link⟩ := device valid fire p mem name
  have matchKey := Option.some.inj ((col link 4).trans key)
  have record := sameCard valid other reg (Or.inl matchKey)
  exact (col link 0).symm.trans ((col record 0).trans (congrArg some plastic))

abbrev pdol (σ : GSubst FV PV) := pair (v σ "TTQ") (pair (v σ "amount") (v σ "UN"))
abbrev body (σ : GSubst FV PV) := pair (pdol σ) (pair (v σ "AIP") (pair (v σ "ATC") (v σ "IAD")))

include valid adm in
theorem qualifier {owner} (reg : Issued ex owner) (plastic : cls (v owner "DeviceType") = cls (lit "Plastic"))
    (quiet : Quiet ex (cls (fr owner "Track2"))) {i r σ} (fire : Execution.Fired T ex i r σ)
    (key : cls (v σ "KM") = cls (fr owner "KM"))
    (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    (dirty : ¬ Clear (exactArgs [cls (ks (v σ "ATC") (v σ "KM")),cls (body σ)]) (macLaws _) cols (p.inst E σ)) :
    cls (v σ "TTQ") = cls (pair (lit "no_cvm_req") (lit "notset")) := by
  obtain ⟨ep,he,τ,j,_,step,hit⟩ := CardCryptograms.origin valid reg quiet _ _ _ key fire p mem dirty
  change ep ∈ [sources[0],sources[1],sources[2],sources[3],sources[4],sources[5],sources[6]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    have eq := arguments_of_hit hit
    have masterKey := (sameMaster (Option.some.inj (argCol eq 0))).trans key
  · have type := Option.some.inj (kind valid reg plastic step R[18].premises[3] (List.getElem_mem ..) rfl (congrArg some masterKey))
    exact (distinctFreeMessages (lit "Apple") (lit "Plastic") (by decide) (by decide) (by decide) type).elim
  · have type := Option.some.inj (kind valid reg plastic step R[19].premises[3] (List.getElem_mem ..) rfl (congrArg some masterKey))
    exact (distinctFreeMessages (lit "Samsung") (lit "Plastic") (by decide) (by decide) (by decide) type).elim
  · exact (parts (parts (Option.some.inj (argCol eq 1))).1).1.symm
  · exact (parts (parts (Option.some.inj (argCol eq 1))).1).1.symm
  · exact (parts (parts (Option.some.inj (argCol eq 1))).1).1.symm
  · have type := Option.some.inj (kind valid reg plastic step R[23].premises[2] (List.getElem_mem ..) rfl (congrArg some masterKey))
    exact (distinctFreeMessages (lit "TapnPinPlastic") (lit "Plastic") (by decide) (by decide) (by decide) type).elim
  · have type := Option.some.inj (kind valid reg plastic step R[24].premises[2] (List.getElem_mem ..) rfl (congrArg some masterKey))
    exact (TerminalRequirements.different adm "Plastic" ((step.firingAt valid).action R[24].actions[0] (List.getElem_mem ..)) type).elim

end Visa_PinPlasticAppleSamsung.PlasticCryptogram
