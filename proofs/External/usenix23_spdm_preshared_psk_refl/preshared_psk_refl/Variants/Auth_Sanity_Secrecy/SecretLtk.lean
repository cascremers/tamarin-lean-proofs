import External.usenix23_spdm_preshared_psk_refl.preshared_psk_refl.Variants.Auth_Sanity_Secrecy.Theory
import TamarinDyLean.ProtocolProofs.ExposureFlow
import TamarinDyLean.Replay.Kernel

namespace spdm_psk_refl.SecretLtk
open Tamarin.Semantics Exposure

private abbrev T := spdm_psk_refl.deep
private abbrev R := T.rules
private abbrev E := T.sig.equations
private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
private def columns : Columns := [("AppDataKey",[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), ("Cert",[0, 1, 2]), ("Device",[0, 1, 2, 3]), ("In",[0]), ("K",[0]), ("KeyExchangeInit",[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]), ("KeyExchangeResp",[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]), ("LTK",[0]), ("Measurement",[0, 1]), ("Out",[0]), ("PK",[0, 1]), ("PSK",[0, 1, 2]), ("RootCert",[0]), ("SharedPK",[0, 1, 2, 3]), ("StateInit",[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]), ("StateResp",[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]), ("TrustAnchor",[0])]

theorem proof : spdm_psk_refl.SecretLtk := by
  intro tr adm θ _ msg_oid _ msg_ltk _ msg_somepk _ time_i seen ⟨j,known⟩
  obtain ⟨ep,he,σ,fire,same⟩ := T.firing_of_action adm.1 seen
  change ep ∈ [(R[4],R[4].actions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨tag,hTag⟩ := fire.sorted (⟨"ltk",.fresh⟩ : Var)
  change σ ⟨"ltk",.fresh⟩ = .fresh tag at hTag
  have args := congrArg (fun f : GFact FV PV E => f.args[1]?) same
  change some (cls (σ ⟨"ltk",.fresh⟩)) = some (cls msg_ltk) at args
  rw [hTag] at args
  change tr.actionOccursAt ⟨"K",false,[cls msg_ltk]⟩ j at known
  rw [← Option.some.inj args] at known
  exact notKnown (T := T) (respects (by decide +kernel) tag) columns adm.1
    (source := ⟨"Honest",false,[cls msg_oid, cls msg_ltk, cls msg_somepk]⟩) (k := 1)
    (by change (T.protocolAndDeductionRules ++ [freshRule]).all (checked columns "Honest") = true; decide +kernel)
    (by decide +kernel) (by change (T.protocolAndDeductionRules ++ [freshRule]).all (·.freshArgument "Honest" 1) = true; decide +kernel) args.symm (by decide) seen known

#tamarin_check_axioms proof
end spdm_psk_refl.SecretLtk
