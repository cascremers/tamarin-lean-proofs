import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.Theory
import TamarinDyLean.ProtocolProofs.ExposureFlow

namespace composition_spdm_fix.RootProtection
open Tamarin.Semantics Exposure
abbrev T := composition_spdm_fix.deep
abbrev E := T.sig.equations
abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
def columns : Columns := [("AppDataKey",[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  ("Cert",[0, 1, 2]),
  ("Device",[0, 1, 2, 3]),
  ("In",[0]),
  ("K",[0]),
  ("KeyExchangeInit",[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]),
  ("KeyExchangeResp",[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]),
  ("LTK",[0, 1]),
  ("Measurement",[0, 1]),
  ("Out",[0]),
  ("PK",[0, 1]),
  ("PSK",[0, 1, 2]),
  ("SharedPK",[0, 1, 2, 3]),
  ("StateInit",[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  ("StateResp",[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  ("TrustAnchor",[0])]
variable {tr : Trace FV PV E}

/-- Every root-key premise originates at the unique model rule that creates
root certificates. The key itself is a freshly allocated ground name. -/
theorem rootSource {t r σ} (fire : FiringAt T tr t r σ) (p : Fact TheoryTerm)
    (hp : p ∈ r.premises) (name : p.name = "RootCert") {key : MsgE FV PV E}
    (arg : (p.inst E σ).args[0]? = some key) :
    ∃ n u, key = cls (.fresh n) ∧ tr.actionOccursAt ⟨"CreateRootCert",false,[key]⟩ u := by
  obtain ⟨ep,he,τ,u,_,prior,eq⟩ := fire.origin p hp
  rw [name] at he
  change ep ∈ [(T.rules[0],T.rules[0].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨n,value⟩ := prior.sorted ⟨"ltk",.fresh⟩
  have same := (congrArg (fun f : GFact FV PV E => f.args[0]?) eq).trans arg
  change some (cls (τ ⟨"ltk",.fresh⟩)) = some key at same
  have event := prior.action T.rules[0].actions[0] (List.getElem_mem ..)
  change tr.actionOccursAt ⟨"CreateRootCert",false,[cls (τ ⟨"ltk",.fresh⟩)]⟩ u at event
  refine ⟨n,u,?_,(Option.some.inj same) ▸ event⟩
  rw [← Option.some.inj same]
  exact congrArg cls value

/-- The selected root key cannot occur in a guarded input field of any
protocol or deduction rule. -/
theorem excluded {key : MsgE FV PV E} {t u r σ n} (root : key = cls (.fresh n))
    (seen : tr.actionOccursAt ⟨"CreateRootCert",false,[key]⟩ u) (fire : FiringAt T tr t r σ)
    (p : Fact TheoryTerm) (hp : p ∈ r.premises) (field : key ∈ select columns (p.inst E σ)) : False := by
  have ok := respects (E := E) (by decide +kernel) n
  have safe := safePremiseUsing ok columns (independent "CreateRootCert")
    (by change (T.protocolAndDeductionRules ++ [freshRule]).all (checked columns "CreateRootCert") = true; decide +kernel)
    (fun fire _ _ h => independent_clear fire (by decide +kernel)
      (by change (T.protocolAndDeductionRules ++ [freshRule]).all (·.freshArgument "CreateRootCert" 0) = true; decide +kernel)
      (show [key][0]? = some (cls (.fresh n)) from congrArg some root) seen h) fire p hp
  have bit := congrFun (safe key field) []
  rw [root] at bit
  change decide (n = n) = false at bit
  simp at bit
end composition_spdm_fix.RootProtection
