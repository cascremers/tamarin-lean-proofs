import External.ssi_reference.ss_theory.Theory
import TamarinDyLean.ProtocolProofs.PremiseArguments
import TamarinDyLean.Replay.Kernel

namespace Reference_SSI
open Tamarin.Semantics CausalPredecessor

theorem CS39_4_acceptance_requires_complete_chain_with_consistent_key.proof : CS39_4_acceptance_requires_complete_chain_with_consistent_key := by
  intro tr admissible θ _ v _ pid _ scred _ i _ ctype _ time_accepted occurrence
  let cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) Reference_SSI.deep.sig.equations
  obtain ⟨entry, emitter, σ, firing, eqn⟩ := Theory.emitter_of_occurs admissible.1 occurrence
  change entry ∈ [(Reference_SSI.deep.rules[30], Reference_SSI.deep.rules[30].actions[1]),
    (Reference_SSI.deep.rules[32], Reference_SSI.deep.rules[32].actions[1])] at emitter
  simp only [List.mem_cons, List.not_mem_nil, or_false] at emitter
  rcases emitter with rfl | rfl
  · let rule_ctype_msg := σ ⟨"ctype", .msg⟩
    let rule_i_msg := σ ⟨"i", .msg⟩
    let rule_pid_msg := σ ⟨"pid", .msg⟩
    let rule_pkI_msg := σ ⟨"pkI", .msg⟩
    let rule_presentation_msg := σ ⟨"presentation", .msg⟩
    let rule_remainingItems_msg := σ ⟨"remainingItems", .msg⟩
    let rule_req_msg := σ ⟨"req", .msg⟩
    let rule_scred_msg := σ ⟨"scred", .msg⟩
    let rule_v_msg := σ ⟨"v", .msg⟩
    have keyEq := congrArg Fact.args eqn
    change [cls rule_v_msg, cls rule_pid_msg, cls rule_scred_msg, cls rule_i_msg, cls rule_ctype_msg] = [cls v, cls pid, cls scred, cls i, cls ctype] at keyEq
    simp only [List.cons.injEq, and_true] at keyEq
    obtain ⟨prior0, xs0, built0, ⟨action0, keys0⟩, before0⟩ :=
      premiseArguments Reference_SSI.deep ⟨"CredentialStatusChecked", false, [.arg 0, .arg 1, .arg 2, .arg 3]⟩ ⟨"CredentialStatusVerified", false, [.arg 0, .arg 1, .arg 2, .arg 3]⟩
        [⟨"CredentialStatusVerified", false, [.arg 0, .arg 1, .arg 2, .arg 3]⟩] 4
        (by decide +kernel) (by decide +kernel) (by intro enabled; contradiction)
        admissible.1 firing Reference_SSI.deep.rules[30].premises[3] (List.getElem_mem (l := Reference_SSI.deep.rules[30].premises) (n := 3) (by decide))
        (List.getElem_mem (n := 0) (by decide)) (k := [cls rule_v_msg, cls rule_pid_msg, cls rule_scred_msg, cls (.pub "valid".toUTF8)]) (by first | rfl | simp only [cls, Msg.cls_app, List.map_cons, List.map_nil]; rfl)
    change some [cls (xs0 0), cls (xs0 1), cls (xs0 2), cls (xs0 3)] = some [cls rule_v_msg, cls rule_pid_msg, cls rule_scred_msg, cls (.pub "valid".toUTF8)] at keys0
    simp only [Option.some.injEq, List.cons.injEq, and_true] at keys0
    change tr.actionOccursAt ⟨"CredentialStatusChecked", false, [cls (xs0 0), cls (xs0 1), cls (xs0 2), cls (xs0 3)]⟩ prior0 at action0
    obtain ⟨prior1, xs1, built1, ⟨action1, keys1⟩, before1⟩ :=
      premiseArguments Reference_SSI.deep ⟨"VerificationMethodResolved", false, [.arg 0, .arg 1, .arg 2, .arg 3, .arg 4]⟩ ⟨"AuthorizationVerified", false, [.arg 0, .arg 1, .arg 2, .arg 3, .arg 5]⟩
        [⟨"AuthorizationCheckPending", false, [.arg 0, .arg 1, .arg 2, .arg 3, .arg 5]⟩,
        ⟨"AuthorizationVerified", false, [.arg 0, .arg 1, .arg 2, .arg 3, .arg 5]⟩] 5
        (by decide +kernel) (by decide +kernel) (by intro enabled; contradiction)
        admissible.1 firing Reference_SSI.deep.rules[30].premises[2] (List.getElem_mem (l := Reference_SSI.deep.rules[30].premises) (n := 2) (by decide))
        (List.getElem_mem (n := 1) (by decide)) (k := [cls rule_v_msg, cls rule_pid_msg, cls rule_scred_msg, cls rule_i_msg, cls rule_pkI_msg]) (by first | rfl | simp only [cls, Msg.cls_app, List.map_cons, List.map_nil]; rfl)
    change some [cls (xs1 0), cls (xs1 1), cls (xs1 2), cls (xs1 3), cls (xs1 4)] = some [cls rule_v_msg, cls rule_pid_msg, cls rule_scred_msg, cls rule_i_msg, cls rule_pkI_msg] at keys1
    simp only [Option.some.injEq, List.cons.injEq, and_true] at keys1
    change tr.actionOccursAt ⟨"VerificationMethodResolved", false, [cls (xs1 0), cls (xs1 1), cls (xs1 2), cls (xs1 3), cls (xs1 4)]⟩ prior1 at action1
    obtain ⟨prior2, xs2, built2, ⟨action2, keys2⟩, before2⟩ :=
      premiseArguments Reference_SSI.deep ⟨"IssuerSignatureVerified", false, [.arg 0, .arg 1, .arg 2, .arg 3, .arg 4, .arg 5]⟩ ⟨"SignatureVerified", false, [.arg 0, .arg 1, .arg 2, .arg 3, .arg 4, .arg 5]⟩
        [⟨"SignatureVerified", false, [.arg 0, .arg 1, .arg 2, .arg 3, .arg 4, .arg 5]⟩] 6
        (by decide +kernel) (by decide +kernel) (by intro enabled; contradiction)
        admissible.1 firing Reference_SSI.deep.rules[30].premises[1] (List.getElem_mem (l := Reference_SSI.deep.rules[30].premises) (n := 1) (by decide))
        (List.getElem_mem (n := 0) (by decide)) (k := [cls rule_v_msg, cls rule_pid_msg, cls rule_scred_msg, cls rule_i_msg, cls rule_ctype_msg, cls rule_pkI_msg]) (by first | rfl | simp only [cls, Msg.cls_app, List.map_cons, List.map_nil]; rfl)
    change some [cls (xs2 0), cls (xs2 1), cls (xs2 2), cls (xs2 3), cls (xs2 4), cls (xs2 5)] = some [cls rule_v_msg, cls rule_pid_msg, cls rule_scred_msg, cls rule_i_msg, cls rule_ctype_msg, cls rule_pkI_msg] at keys2
    simp only [Option.some.injEq, List.cons.injEq, and_true] at keys2
    change tr.actionOccursAt ⟨"IssuerSignatureVerified", false, [cls (xs2 0), cls (xs2 1), cls (xs2 2), cls (xs2 3), cls (xs2 4), cls (xs2 5)]⟩ prior2 at action2
    obtain ⟨prior3, xs3, built3, ⟨action3, keys3⟩, before3⟩ :=
      premiseArguments Reference_SSI.deep ⟨"IssuerAuthorizationChecked", false, [.arg 0, .arg 1, .arg 2, .arg 3, .arg 4, .arg 5]⟩ ⟨"AuthorizationVerified", false, [.arg 0, .arg 1, .arg 2, .arg 3, .arg 4, .arg 5]⟩
        [⟨"AuthorizationVerified", false, [.arg 0, .arg 1, .arg 2, .arg 3, .arg 4, .arg 5]⟩] 6
        (by decide +kernel) (by decide +kernel) (by intro enabled; contradiction)
        admissible.1 firing Reference_SSI.deep.rules[30].premises[2] (List.getElem_mem (l := Reference_SSI.deep.rules[30].premises) (n := 2) (by decide))
        (List.getElem_mem (n := 0) (by decide)) (k := [cls rule_v_msg, cls rule_pid_msg, cls rule_scred_msg, cls rule_i_msg, cls rule_ctype_msg, cls rule_pkI_msg]) (by first | rfl | simp only [cls, Msg.cls_app, List.map_cons, List.map_nil]; rfl)
    change some [cls (xs3 0), cls (xs3 1), cls (xs3 2), cls (xs3 3), cls (xs3 4), cls (xs3 5)] = some [cls rule_v_msg, cls rule_pid_msg, cls rule_scred_msg, cls rule_i_msg, cls rule_ctype_msg, cls rule_pkI_msg] at keys3
    simp only [Option.some.injEq, List.cons.injEq, and_true] at keys3
    change tr.actionOccursAt ⟨"IssuerAuthorizationChecked", false, [cls (xs3 0), cls (xs3 1), cls (xs3 2), cls (xs3 3), cls (xs3 4), cls (xs3 5)]⟩ prior3 at action3
    refine ⟨rule_pkI_msg, Reference_SSI.deep.built_term (by intro h; contradiction) firing.sorted (.var ⟨"pkI", .msg⟩) (by decide), prior1, prior2, prior3, prior0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change tr.actionOccursAt ⟨"VerificationMethodResolved", false, [cls v, cls pid, cls scred, cls i, cls rule_pkI_msg]⟩ prior1
      grind
    · change tr.actionOccursAt ⟨"IssuerSignatureVerified", false, [cls v, cls pid, cls scred, cls i, cls ctype, cls rule_pkI_msg]⟩ prior2
      grind
    · change tr.actionOccursAt ⟨"IssuerAuthorizationChecked", false, [cls v, cls pid, cls scred, cls i, cls ctype, cls rule_pkI_msg]⟩ prior3
      grind
    · change tr.actionOccursAt ⟨"CredentialStatusChecked", false, [cls v, cls pid, cls scred, cls (.pub "valid".toUTF8)]⟩ prior0
      grind
    · exact before1
    · exact before2
    · exact before3
    · exact before0
  · let rule_ctype_msg := σ ⟨"ctype", .msg⟩
    let rule_i_msg := σ ⟨"i", .msg⟩
    let rule_pid_msg := σ ⟨"pid", .msg⟩
    let rule_pkI_msg := σ ⟨"pkI", .msg⟩
    let rule_presentation_msg := σ ⟨"presentation", .msg⟩
    let rule_remainingItems_msg := σ ⟨"remainingItems", .msg⟩
    let rule_req_msg := σ ⟨"req", .msg⟩
    let rule_scred_msg := σ ⟨"scred", .msg⟩
    let rule_v_msg := σ ⟨"v", .msg⟩
    have keyEq := congrArg Fact.args eqn
    change [cls rule_v_msg, cls rule_pid_msg, cls rule_scred_msg, cls rule_i_msg, cls rule_ctype_msg] = [cls v, cls pid, cls scred, cls i, cls ctype] at keyEq
    simp only [List.cons.injEq, and_true] at keyEq
    obtain ⟨prior0, xs0, built0, ⟨action0, keys0⟩, before0⟩ :=
      premiseArguments Reference_SSI.deep ⟨"CredentialStatusChecked", false, [.arg 0, .arg 1, .arg 2, .arg 3]⟩ ⟨"CredentialStatusVerified", false, [.arg 0, .arg 1, .arg 2, .arg 3]⟩
        [⟨"CredentialStatusVerified", false, [.arg 0, .arg 1, .arg 2, .arg 3]⟩] 4
        (by decide +kernel) (by decide +kernel) (by intro enabled; contradiction)
        admissible.1 firing Reference_SSI.deep.rules[32].premises[3] (List.getElem_mem (l := Reference_SSI.deep.rules[32].premises) (n := 3) (by decide))
        (List.getElem_mem (n := 0) (by decide)) (k := [cls rule_v_msg, cls rule_pid_msg, cls rule_scred_msg, cls (.pub "valid".toUTF8)]) (by first | rfl | simp only [cls, Msg.cls_app, List.map_cons, List.map_nil]; rfl)
    change some [cls (xs0 0), cls (xs0 1), cls (xs0 2), cls (xs0 3)] = some [cls rule_v_msg, cls rule_pid_msg, cls rule_scred_msg, cls (.pub "valid".toUTF8)] at keys0
    simp only [Option.some.injEq, List.cons.injEq, and_true] at keys0
    change tr.actionOccursAt ⟨"CredentialStatusChecked", false, [cls (xs0 0), cls (xs0 1), cls (xs0 2), cls (xs0 3)]⟩ prior0 at action0
    obtain ⟨prior1, xs1, built1, ⟨action1, keys1⟩, before1⟩ :=
      premiseArguments Reference_SSI.deep ⟨"VerificationMethodResolved", false, [.arg 0, .arg 1, .arg 2, .arg 3, .arg 4]⟩ ⟨"AuthorizationVerified", false, [.arg 0, .arg 1, .arg 2, .arg 3, .arg 5]⟩
        [⟨"AuthorizationCheckPending", false, [.arg 0, .arg 1, .arg 2, .arg 3, .arg 5]⟩,
        ⟨"AuthorizationVerified", false, [.arg 0, .arg 1, .arg 2, .arg 3, .arg 5]⟩] 5
        (by decide +kernel) (by decide +kernel) (by intro enabled; contradiction)
        admissible.1 firing Reference_SSI.deep.rules[32].premises[2] (List.getElem_mem (l := Reference_SSI.deep.rules[32].premises) (n := 2) (by decide))
        (List.getElem_mem (n := 1) (by decide)) (k := [cls rule_v_msg, cls rule_pid_msg, cls rule_scred_msg, cls rule_i_msg, cls rule_pkI_msg]) (by first | rfl | simp only [cls, Msg.cls_app, List.map_cons, List.map_nil]; rfl)
    change some [cls (xs1 0), cls (xs1 1), cls (xs1 2), cls (xs1 3), cls (xs1 4)] = some [cls rule_v_msg, cls rule_pid_msg, cls rule_scred_msg, cls rule_i_msg, cls rule_pkI_msg] at keys1
    simp only [Option.some.injEq, List.cons.injEq, and_true] at keys1
    change tr.actionOccursAt ⟨"VerificationMethodResolved", false, [cls (xs1 0), cls (xs1 1), cls (xs1 2), cls (xs1 3), cls (xs1 4)]⟩ prior1 at action1
    obtain ⟨prior2, xs2, built2, ⟨action2, keys2⟩, before2⟩ :=
      premiseArguments Reference_SSI.deep ⟨"IssuerSignatureVerified", false, [.arg 0, .arg 1, .arg 2, .arg 3, .arg 4, .arg 5]⟩ ⟨"SignatureVerified", false, [.arg 0, .arg 1, .arg 2, .arg 3, .arg 4, .arg 5]⟩
        [⟨"SignatureVerified", false, [.arg 0, .arg 1, .arg 2, .arg 3, .arg 4, .arg 5]⟩] 6
        (by decide +kernel) (by decide +kernel) (by intro enabled; contradiction)
        admissible.1 firing Reference_SSI.deep.rules[32].premises[1] (List.getElem_mem (l := Reference_SSI.deep.rules[32].premises) (n := 1) (by decide))
        (List.getElem_mem (n := 0) (by decide)) (k := [cls rule_v_msg, cls rule_pid_msg, cls rule_scred_msg, cls rule_i_msg, cls rule_ctype_msg, cls rule_pkI_msg]) (by first | rfl | simp only [cls, Msg.cls_app, List.map_cons, List.map_nil]; rfl)
    change some [cls (xs2 0), cls (xs2 1), cls (xs2 2), cls (xs2 3), cls (xs2 4), cls (xs2 5)] = some [cls rule_v_msg, cls rule_pid_msg, cls rule_scred_msg, cls rule_i_msg, cls rule_ctype_msg, cls rule_pkI_msg] at keys2
    simp only [Option.some.injEq, List.cons.injEq, and_true] at keys2
    change tr.actionOccursAt ⟨"IssuerSignatureVerified", false, [cls (xs2 0), cls (xs2 1), cls (xs2 2), cls (xs2 3), cls (xs2 4), cls (xs2 5)]⟩ prior2 at action2
    obtain ⟨prior3, xs3, built3, ⟨action3, keys3⟩, before3⟩ :=
      premiseArguments Reference_SSI.deep ⟨"IssuerAuthorizationChecked", false, [.arg 0, .arg 1, .arg 2, .arg 3, .arg 4, .arg 5]⟩ ⟨"AuthorizationVerified", false, [.arg 0, .arg 1, .arg 2, .arg 3, .arg 4, .arg 5]⟩
        [⟨"AuthorizationVerified", false, [.arg 0, .arg 1, .arg 2, .arg 3, .arg 4, .arg 5]⟩] 6
        (by decide +kernel) (by decide +kernel) (by intro enabled; contradiction)
        admissible.1 firing Reference_SSI.deep.rules[32].premises[2] (List.getElem_mem (l := Reference_SSI.deep.rules[32].premises) (n := 2) (by decide))
        (List.getElem_mem (n := 0) (by decide)) (k := [cls rule_v_msg, cls rule_pid_msg, cls rule_scred_msg, cls rule_i_msg, cls rule_ctype_msg, cls rule_pkI_msg]) (by first | rfl | simp only [cls, Msg.cls_app, List.map_cons, List.map_nil]; rfl)
    change some [cls (xs3 0), cls (xs3 1), cls (xs3 2), cls (xs3 3), cls (xs3 4), cls (xs3 5)] = some [cls rule_v_msg, cls rule_pid_msg, cls rule_scred_msg, cls rule_i_msg, cls rule_ctype_msg, cls rule_pkI_msg] at keys3
    simp only [Option.some.injEq, List.cons.injEq, and_true] at keys3
    change tr.actionOccursAt ⟨"IssuerAuthorizationChecked", false, [cls (xs3 0), cls (xs3 1), cls (xs3 2), cls (xs3 3), cls (xs3 4), cls (xs3 5)]⟩ prior3 at action3
    refine ⟨rule_pkI_msg, Reference_SSI.deep.built_term (by intro h; contradiction) firing.sorted (.var ⟨"pkI", .msg⟩) (by decide), prior1, prior2, prior3, prior0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change tr.actionOccursAt ⟨"VerificationMethodResolved", false, [cls v, cls pid, cls scred, cls i, cls rule_pkI_msg]⟩ prior1
      grind
    · change tr.actionOccursAt ⟨"IssuerSignatureVerified", false, [cls v, cls pid, cls scred, cls i, cls ctype, cls rule_pkI_msg]⟩ prior2
      grind
    · change tr.actionOccursAt ⟨"IssuerAuthorizationChecked", false, [cls v, cls pid, cls scred, cls i, cls ctype, cls rule_pkI_msg]⟩ prior3
      grind
    · change tr.actionOccursAt ⟨"CredentialStatusChecked", false, [cls v, cls pid, cls scred, cls (.pub "valid".toUTF8)]⟩ prior0
      grind
    · exact before1
    · exact before2
    · exact before3
    · exact before0

#tamarin_check_axioms CS39_4_acceptance_requires_complete_chain_with_consistent_key.proof
end Reference_SSI
