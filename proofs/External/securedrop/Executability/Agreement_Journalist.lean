import External.securedrop.Executability.ReplyOrigins

namespace SecureDrop.Agreement_Journalist
open Tamarin.Semantics GroundExecution CipherFields
open CipherOrigins (power)
open SourceKeys (col parts)
set_option maxHeartbeats 1500000

private theorem pkCong {a b : M} (h : cls a = cls b) : cls (pk a) = cls (pk b) :=
  Msg.cls_eq_iff.mpr (.cong "pk" [] [] (Msg.cls_eq_iff.mp h))

private theorem authenticated {ex : PrivateKeys.Exe} (adm : T.Admits ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i σ} (finish : Execution.Fired T ex i R[32] σ) {j τ} (issue : Execution.Fired T ex j R[22] τ)
    (key : cls (pk (fr τ "j_apke_sk")) = cls (msg σ "j_apke_pk")) :
    ∃ pass, cls (msg σ "s_apke_sk") = cls (PrivateKeys.sourceSecret pass) ∧
      cls (msg σ "ct1") = cls (.app "APKE_Enc" (ReplyOrigins.recvArgs σ (fr τ "j_apke_sk"))) := by
  obtain ⟨ep,he,ν,v,_,reg,eq⟩ := finish.origin valid R[32].premises[5] (List.getElem_mem ..)
  change ep ∈ [(R[17],R[17].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have source : cls (PrivateKeys.sourceSecret (fr ν "passphrase")) = cls (msg σ "s_apke_sk") := Option.some.inj (col eq 2)
  refine ⟨_,source.symm,?_⟩
  have honestS := (reg.firingAt valid).action R[17].actions[2] (List.getElem_mem ..)
  change ex.trace.actionOccursAt (row "Honest" [cls (pk (PrivateKeys.sourceSecret (fr ν "passphrase")))]) _ at honestS
  rw [pkCong source] at honestS
  have honestJ := (issue.firingAt valid).action R[22].actions[3] (List.getElem_mem ..)
  have dec := (finish.firingAt valid).action R[32].actions[0] (List.getElem_mem ..)
  let plaintext := pair (lit "submission") (msg σ "m")
  change ex.trace.actionOccursAt (row "APKE_Dec" [cls (msg σ "ct1"),cls (msg σ "j_apke_pk"),cls (msg σ "s_apke_sk"),
    cls (pub σ "NR"),cls (power (msg σ "s_fetching_sk")),cls plaintext]) _ at dec
  rw [← key] at dec
  let env : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨env.subst,fun _ => 0⟩
  have built (n : Nat) (hn : n < 6) := T.built_term SourceKeys.signature.natsyms finish.sorted
    (R[32].actions[0].args[n]'hn) (List.all_eq_true.mp (by decide : R[32].actions[0].args.all (·.declared T.sig) = true) _ (List.getElem_mem ..))
  have secretBuilt := T.built_term SourceKeys.signature.natsyms issue.sorted (.var ⟨"j_apke_sk",.fresh⟩) (by decide)
  have nonbot : ¬ EqE E plaintext (.app "bot" []) := by
    intro same
    have name := (TamarinDyLean.free_application_fields SourceKeys.signature (f := "pair") (g := "bot")
      (xs := [lit "submission",msg σ "m"]) (ys := []) (by decide) (by decide)
      (by decide : T.sig.hasSym "pair" 2 = true) (by decide) (Msg.cls_eq_iff.mpr same)).1
    contradiction
  exact Msg.cls_eq_iff.mpr (adm SecureDrop.APKE_OutsiderAuth2.deep
    (List.getElem_mem (l := T.restrictions) (n := 2) (by decide)) θ env.sorted
    _ (built 0 (by decide)) _ secretBuilt _ (built 2 (by decide)) _ (built 3 (by decide))
    _ (built 4 (by decide)) _ (built 5 (by decide)) _ _ _ ⟨⟨⟨dec,honestJ⟩,honestS⟩,nonbot⟩)

theorem proof : SecureDrop.Agreement_Journalist := by
  intro tr adm θ _ pj _ nr _ ps _ fs _ m _ time seen
  by_cases room : ∃ t, tr.actionOccursAt (row "Reveal_Newsroom_Key" [cls nr]) t ∧ t < time
  · exact .inr room
  by_cases sig : ∃ k : M, k.Built T.sig ∧ ∃ t, tr.actionOccursAt (row "Reveal_Journalist_SIG_Key" [cls nr,cls k]) t ∧ t < time
  · exact .inl (.inr sig)
  by_cases leak : ∃ t, tr.actionOccursAt (row "Reveal_Journalist_APKE" [cls pj]) t ∧ t < time
  · exact .inl (.inl (.inl (.inr leak)))
  obtain ⟨ex,valid,rfl⟩ := adm.1
  obtain ⟨ep,he,σ,i,finish,rfl,fields⟩ := Execution.fired_of_action valid
    (f := row "Source_Received" [cls ps,cls fs,cls pj,cls nr,cls m]) seen
  change ep ∈ [(R[32],R[32].actions[4])] at he
  obtain rfl := List.mem_singleton.mp he
  have nrEq : cls (pub σ "NR") = cls nr := Option.some.inj (col fields 3)
  obtain ⟨τ,j,issued,key⟩ := RegisteredJournalist.enrolled adm.2 valid finish
    (fun u before h => room ⟨u,nrEq ▸ h,before⟩) (fun k hk u before h => sig ⟨k,hk,u,nrEq ▸ h,before⟩)
  obtain ⟨pass,recipient,auth⟩ := authenticated adm.2 valid finish issued key
  obtain ⟨tag,value⟩ := (show ∃ n, fr τ "j_apke_sk" = .fresh n from issued.sorted ⟨"j_apke_sk",.fresh⟩)
  have publicEq := key.trans (Option.some.inj (col fields 2))
  rw [value] at auth publicEq
  have quiet : PrivateKeys.Quiet ex.trace .journalistLongTerm (.fresh tag) i :=
    fun u before h => leak ⟨u,publicEq ▸ h,before⟩
  obtain ⟨ν,u,lt,send,args⟩ := ReplyOrigins.submitted valid issued value finish quiet recipient auth
  have arg (n : Nat) := congrArg (fun xs : List C => xs[n]?) args
  have sender : cls (pk (fr ν "j_apke_sk")) = cls pj := (pkCong (Option.some.inj (arg 0))).trans publicEq
  have source : cls (msg ν "s_apke_pk") = cls ps := (Option.some.inj (arg 1)).trans (Option.some.inj (col fields 0))
  have newsroom : cls (pub ν "NR") = cls nr := (Option.some.inj (arg 3)).trans nrEq
  have fetch : cls (msg ν "s_fetching_pk") = cls fs := (Option.some.inj (arg 4)).trans (Option.some.inj (col fields 1))
  have content : cls (fr ν "msg") = cls m := (parts (Option.some.inj (arg 2))).2.trans (Option.some.inj (col fields 4))
  apply Or.inl ∘ Or.inl ∘ Or.inl ∘ Or.inl
  refine ⟨fr ν "id", T.built_term SourceKeys.signature.natsyms send.sorted (.var ⟨"id",.fresh⟩) (by decide),
    msg ν "j_eapke_pk",send.sorted ⟨"j_eapke_pk",.msg⟩,((u+1 : Nat) : Rat),?_,Rat.natCast_lt_natCast.mpr (Nat.succ_lt_succ lt)⟩
  change ex.trace.actionOccursAt (row "JournalistSubmission" [_,cls pj,_,cls nr,cls ps,cls fs,cls m]) _
  rw [← sender,← newsroom,← source,← fetch,← content]
  exact (send.firingAt valid).action R[36].actions[2] (List.getElem_mem ..)

#tamarin_check_axioms proof
end SecureDrop.Agreement_Journalist
