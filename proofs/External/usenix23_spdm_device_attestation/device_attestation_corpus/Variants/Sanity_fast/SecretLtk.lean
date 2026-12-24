import External.usenix23_spdm_device_attestation.device_attestation_corpus.Variants.Sanity_fast.Theory
import TamarinDyLean.ProtocolProofs.ExposureFlow
import TamarinDyLean.Replay.Kernel

namespace initphase_device_attestation.SecretLtk
open Tamarin.Semantics Exposure

private abbrev T := initphase_device_attestation.deep
private abbrev R := T.rules
private abbrev E := T.sig.equations
private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
private def columns : Columns := [("Cert",[0, 1, 2]), ("Device",[0, 1, 2, 3]), ("In",[0]), ("K",[0]), ("LTK",[0]), ("Measurement",[0, 1]), ("Out",[0]), ("PK",[0, 1]), ("PSK",[0, 1, 2]), ("RootCert",[0]), ("SharedPK",[0, 1, 2, 3]), ("StateInit",[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]), ("StateResp",[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]), ("TrustAnchor",[0])]

theorem proof : initphase_device_attestation.SecretLtk := by
  intro tr adm θ _ msg_oid _ msg_somepk _ msg_ltk _ time_i seen ⟨j,known⟩
  obtain ⟨ep,he,σ,fire,same⟩ := T.firing_of_action adm.1 seen
  change ep ∈ [(R[3],R[3].actions[4]), (R[3],R[3].actions[5]), (R[4],R[4].actions[1])] at he
  have args := congrArg (fun f : GFact FV PV E => f.args[1]?) same
  obtain ⟨tag,hTag⟩ : ∃ n, cls msg_ltk = cls (.fresh n) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl
    · obtain ⟨n,value⟩ := fire.sorted ⟨"ltk1",.fresh⟩
      change some (cls (σ ⟨"ltk1",.fresh⟩)) = some (cls msg_ltk) at args
      exact ⟨n,(Option.some.inj args).symm.trans (congrArg cls value)⟩
    · obtain ⟨n,value⟩ := fire.sorted ⟨"ltk2",.fresh⟩
      change some (cls (σ ⟨"ltk2",.fresh⟩)) = some (cls msg_ltk) at args
      exact ⟨n,(Option.some.inj args).symm.trans (congrArg cls value)⟩
    · obtain ⟨n,value⟩ := fire.sorted ⟨"ltk",.fresh⟩
      change some (cls (σ ⟨"ltk",.fresh⟩)) = some (cls msg_ltk) at args
      exact ⟨n,(Option.some.inj args).symm.trans (congrArg cls value)⟩
  change tr.actionOccursAt ⟨"K",false,[cls msg_ltk]⟩ j at known
  rw [hTag] at known
  exact notKnown (T := T) (respects (by decide +kernel) tag) columns adm.1
    (source := ⟨"Honest",false,[cls msg_oid, cls msg_ltk, cls msg_somepk]⟩) (k := 1)
    (by change (T.protocolAndDeductionRules ++ [freshRule]).all (checked columns "Honest") = true; decide +kernel)
    (by decide +kernel) (by change (T.protocolAndDeductionRules ++ [freshRule]).all (·.freshArgument "Honest" 1) = true; decide +kernel) (congrArg some hTag) (by decide) seen known

#tamarin_check_axioms proof
end initphase_device_attestation.SecretLtk
