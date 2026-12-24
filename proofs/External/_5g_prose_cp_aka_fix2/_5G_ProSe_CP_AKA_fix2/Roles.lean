import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.Channel
import TamarinDyLean.ProtocolProofs.FreshAction
import TamarinDyLean.ProtocolProofs.Coaction

namespace CP_5G_Prose_authentication_protocol.Roles
open Tamarin.Semantics Channel

abbrev T := CP_5G_Prose_authentication_protocol.deep
abbrev R := T.rules
abbrev row (s : String) (xs : List (MsgE FV PV E)) : GFact FV PV E := ⟨s,false,xs⟩

private theorem identities {tr : Trace FV PV E} {t σ} (σfire : FiringAt T tr t R[29] σ) :
    (∃ u, tr.actionOccursAt (row "ServNet" [cls (σ ⟨"idSN",.fresh⟩)]) u) ∧
    ∃ v, tr.actionOccursAt (row "CreateRelay" [cls (σ ⟨"supi_relay",.msg⟩)]) v := by
  obtain ⟨ep,he,x,xTime,_,xfire,xEq⟩ := σfire.origin R[29].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[22],R[22].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have xidSN : cls (x ⟨"idSN",.fresh⟩) = cls (σ ⟨"idSN",.fresh⟩) := Option.some.inj (congrArg (fun a : GFact FV PV E => a.args[1]?) xEq)
  have xsupi_relay : cls (x ⟨"supi_relay",.msg⟩) = cls (σ ⟨"supi_relay",.msg⟩) := Option.some.inj (congrArg (fun a : GFact FV PV E => a.args[3]?) xEq)
  obtain ⟨ep,he,y,yTime,_,yfire,yEq⟩ := xfire.origin R[22].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[20],R[20].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have yidSN : cls (y ⟨"idSN",.fresh⟩) = cls (x ⟨"idSN",.fresh⟩) := Option.some.inj (congrArg (fun a : GFact FV PV E => a.args[1]?) yEq)
  have ysupi_relay : cls (y ⟨"supi_relay",.msg⟩) = cls (x ⟨"supi_relay",.msg⟩) := Option.some.inj (congrArg (fun a : GFact FV PV E => a.args[3]?) yEq)
  obtain ⟨ep,he,a,aTime,_,afire,aEq⟩ := yfire.origin R[20].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[4],R[4].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have aidSN : cls (a ⟨"idSN",.fresh⟩) = cls (y ⟨"idSN",.fresh⟩) := Option.some.inj (congrArg (fun a : GFact FV PV E => a.args[0]?) aEq)
  obtain ⟨ep,he,b,bTime,_,bfire,bEq⟩ := yfire.origin R[20].premises[2] (List.getElem_mem ..)
  change ep ∈ [(R[8],R[8].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have bsupi_relay : cls (b ⟨"supi_relay",.fresh⟩) = cls (y ⟨"supi_relay",.msg⟩) := Option.some.inj (congrArg (fun a : GFact FV PV E => a.args[1]?) bEq)
  have network := afire.action R[4].actions[0] (List.getElem_mem ..)
  change tr.actionOccursAt (row "ServNet" [cls (a ⟨"idSN",.fresh⟩)]) _ at network
  have relay := bfire.action R[8].actions[0] (List.getElem_mem ..)
  change tr.actionOccursAt (row "CreateRelay" [cls (b ⟨"supi_relay",.fresh⟩)]) _ at relay
  rw [aidSN,yidSN,xidSN] at network
  rw [bsupi_relay,ysupi_relay,xsupi_relay] at relay
  exact ⟨⟨aTime,network⟩,bTime,relay⟩

theorem distinct {tr : Trace FV PV E} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {t u σ τ} (first : FiringAt T tr t R[29] σ) (second : FiringAt T tr u R[29] τ) :
    cls (τ ⟨"idSN",.fresh⟩) ≠ cls (σ ⟨"supi_relay",.msg⟩) := by
  intro same
  obtain ⟨_,v,relay⟩ := identities first
  obtain ⟨⟨j,network⟩,_⟩ := identities second
  rw [same] at network
  have times := Theory.fresh_action_time valid (by decide +kernel) 0 0
    (by change (T.protocolAndDeductionRules ++ [freshRule]).all (·.freshArgument "ServNet" 0) = true; decide +kernel)
    (by change (T.protocolAndDeductionRules ++ [freshRule]).all (·.freshArgument "CreateRelay" 0) = true; decide +kernel)
    rfl rfl network relay
  subst j
  exact Theory.exclusive_actions valid "ServNet" "CreateRelay" rfl rfl (by decide +kernel) network relay

end CP_5G_Prose_authentication_protocol.Roles
