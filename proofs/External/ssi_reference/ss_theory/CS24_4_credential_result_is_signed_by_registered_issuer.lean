import External.ssi_reference.ss_theory.Theory
import TamarinDyLean.ProtocolProofs.PremiseArguments
import TamarinDyLean.Replay.Kernel

namespace Reference_SSI
open Tamarin.Semantics CausalPredecessor

theorem CS24_4_credential_result_is_signed_by_registered_issuer.proof : CS24_4_credential_result_is_signed_by_registered_issuer := by
  intro tr admissible θ _ iid _ i _ h _ ctype _ scred _ time_issued occurrence
  let cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) Reference_SSI.deep.sig.equations
  obtain ⟨entry, emitter, σ, firing, eqn⟩ := Theory.emitter_of_occurs admissible.1 occurrence
  change entry ∈ [(Reference_SSI.deep.rules[13], Reference_SSI.deep.rules[13].actions[2])] at emitter
  simp only [List.mem_cons, List.not_mem_nil, or_false] at emitter
  rcases emitter with rfl
  · let rule_meta_fresh := σ ⟨"meta", .fresh⟩
    let rule_ctype_msg := σ ⟨"ctype", .msg⟩
    let rule_h_msg := σ ⟨"h", .msg⟩
    let rule_i_msg := σ ⟨"i", .msg⟩
    let rule_iid_msg := σ ⟨"iid", .msg⟩
    let rule_pdata_msg := σ ⟨"pdata", .msg⟩
    let rule_reqAttrs_msg := σ ⟨"reqAttrs", .msg⟩
    let rule_skI_msg := σ ⟨"skI", .msg⟩
    let rule_w_msg := σ ⟨"w", .msg⟩
    have keyEq := congrArg Fact.args eqn
    change [cls rule_iid_msg, cls rule_i_msg, cls rule_h_msg, cls rule_ctype_msg, cls (.app "scred" [(.app "cred" [rule_i_msg, rule_h_msg, rule_ctype_msg, rule_pdata_msg, rule_meta_fresh]), (.app "sign" [(.app "cred" [rule_i_msg, rule_h_msg, rule_ctype_msg, rule_pdata_msg, rule_meta_fresh]), rule_skI_msg])])] = [cls iid, cls i, cls h, cls ctype, cls scred] at keyEq
    simp only [List.cons.injEq, and_true] at keyEq
    have action0 := firing.together Reference_SSI.deep.rules[13].actions[3] (List.getElem_mem (l := Reference_SSI.deep.rules[13].actions) (n := 3) (by decide))
    change tr.actionOccursAt ⟨"SignedCredentialOrigin", false, [cls (.app "scred" [(.app "cred" [rule_i_msg, rule_h_msg, rule_ctype_msg, rule_pdata_msg, rule_meta_fresh]), (.app "sign" [(.app "cred" [rule_i_msg, rule_h_msg, rule_ctype_msg, rule_pdata_msg, rule_meta_fresh]), rule_skI_msg])]), cls rule_i_msg, cls rule_skI_msg]⟩ time_issued at action0
    obtain ⟨prior1, xs1, built1, ⟨action1, keys1⟩, before1⟩ :=
      premiseArguments Reference_SSI.deep ⟨"IssuerRegistered", false, [.arg 0, .arg 1, .arg 2]⟩ ⟨"IssuerRegistryEntry", true, [.arg 0, .arg 1, .arg 2]⟩
        [⟨"IssuerRegistryEntry", true, [.arg 0, .arg 1, .arg 2]⟩] 3
        (by decide +kernel) (by decide +kernel) (by intro enabled; contradiction)
        admissible.1 firing Reference_SSI.deep.rules[13].premises[5] (List.getElem_mem (l := Reference_SSI.deep.rules[13].premises) (n := 5) (by decide))
        (List.getElem_mem (n := 0) (by decide)) (k := [cls rule_i_msg, cls (.app "pk" [rule_skI_msg]), cls rule_ctype_msg]) (by first | rfl | simp only [cls, Msg.cls_app, List.map_cons, List.map_nil]; rfl)
    change some [cls (xs1 0), cls (xs1 1), cls (xs1 2)] = some [cls rule_i_msg, cls (.app "pk" [rule_skI_msg]), cls rule_ctype_msg] at keys1
    simp only [Option.some.injEq, List.cons.injEq, and_true] at keys1
    change tr.actionOccursAt ⟨"IssuerRegistered", false, [cls (xs1 0), cls (xs1 1), cls (xs1 2)]⟩ prior1 at action1
    refine ⟨rule_skI_msg, Reference_SSI.deep.built_term (by intro h; contradiction) firing.sorted (.var ⟨"skI", .msg⟩) (by decide), time_issued, prior1, ?_, ?_, ?_⟩
    · change tr.actionOccursAt ⟨"SignedCredentialOrigin", false, [cls scred, cls i, cls rule_skI_msg]⟩ time_issued
      try simp only [cls, Msg.cls_app, List.map_cons, List.map_nil] at *
      grind
    · change tr.actionOccursAt ⟨"IssuerRegistered", false, [cls i, cls (.app "pk" [rule_skI_msg]), cls ctype]⟩ prior1
      try simp only [cls, Msg.cls_app, List.map_cons, List.map_nil] at *
      grind
    · exact before1

#tamarin_check_axioms CS24_4_credential_result_is_signed_by_registered_issuer.proof
end Reference_SSI
