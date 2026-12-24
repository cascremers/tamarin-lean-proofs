import External.securedrop.Executability.CipherOrigins
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace SecureDrop.Agreement_Source
open Tamarin.Semantics GroundExecution CipherFields CipherOrigins
open SourceKeys (col parts)
open PrivateKeys (sourceSecret)
set_option maxHeartbeats 1500000

private theorem pkCong {a b : M} (h : cls a = cls b) : cls (pk a) = cls (pk b) :=
  Msg.cls_eq_iff.mpr (.cong "pk" [] [] (Msg.cls_eq_iff.mp h))

private theorem authenticated {ex : PrivateKeys.Exe} (adm : T.Admits ex.trace)
    (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i σ} (finish : Execution.Fired T ex i R[35] σ)
    {j τ} (source : Execution.Fired T ex j R[17] τ)
    (key : cls (msg σ "s_apke_pk") = cls (pk (sourceSecret (fr τ "passphrase")))) :
    cls (msg σ "ct1") = cls (.app "APKE_Enc" (recvArgs σ (sourceSecret (fr τ "passphrase")))) := by
  obtain ⟨ep,he,ν,v,_,reg,eq⟩ := finish.origin valid R[35].premises[3] (List.getElem_mem ..)
  change ep ∈ [(R[26],R[26].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have recipient : cls (pk (fr ν "j_eapke_sk")) = cls (pk (fr σ "j_eapke_sk")) := pkCong (Option.some.inj (col eq 2))
  have honestR := (reg.firingAt valid).action R[26].actions[1] (List.getElem_mem ..)
  change ex.trace.actionOccursAt (row "Honest" [cls (pk (fr ν "j_eapke_sk"))]) _ at honestR
  rw [recipient] at honestR
  have honestS := (source.firingAt valid).action R[17].actions[2] (List.getElem_mem ..)
  have dec := (finish.firingAt valid).action R[35].actions[0] (List.getElem_mem ..)
  let plaintext := body (power (msg σ "k")) (msg σ "s_pke_pk") (msg σ "m")
  change ex.trace.actionOccursAt (row "APKE_Dec" [cls (msg σ "ct1"),cls (msg σ "s_apke_pk"),cls (fr σ "j_eapke_sk"),
    cls (pub σ "NR"),cls (power (fr σ "j_fetching_sk")),cls plaintext]) _ at dec
  rw [key] at dec
  let env : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨env.subst,fun _ => 0⟩
  have built (n : Nat) (hn : n < 6) := T.built_term SourceKeys.signature.natsyms finish.sorted
    (R[35].actions[0].args[n]'hn) (List.all_eq_true.mp (by decide : R[35].actions[0].args.all (·.declared T.sig) = true) _ (List.getElem_mem ..))
  have secretBuilt := T.built_term SourceKeys.signature.natsyms source.sorted R[17].actions[6].args[0] (by decide +kernel)
  have nonbot : ¬ EqE E plaintext (.app "bot" []) := by
    intro same
    have name := (TamarinDyLean.free_application_fields SourceKeys.signature (f := "pair") (g := "bot")
      (xs := [lit "submission",pair (power (msg σ "k")) (pair (msg σ "s_pke_pk") (msg σ "m"))]) (ys := [])
      (by decide) (by decide) (by decide : T.sig.hasSym "pair" 2 = true) (by decide) (Msg.cls_eq_iff.mpr same)).1
    contradiction
  exact Msg.cls_eq_iff.mpr (adm SecureDrop.APKE_OutsiderAuth2.deep
    (List.getElem_mem (l := T.restrictions) (n := 2) (by decide)) θ env.sorted
    (msg σ "ct1") (built 0 (by decide)) _ secretBuilt _ (built 2 (by decide)) _ (built 3 (by decide))
    _ (built 4 (by decide)) plaintext (built 5 (by decide)) _ _ _ ⟨⟨⟨dec,honestS⟩,honestR⟩,nonbot⟩)

theorem proof : SecureDrop.Agreement_Source := by
  intro tr adm θ _ ej _ fj _ nr _ fs _ ps _ m _ time seen
  by_cases absent : ¬ ∃ t, tr.actionOccursAt (row "Source" [cls ps]) t
  · exact .inl (.inl (.inr absent))
  have registered := Classical.not_not.mp absent
  by_cases leak : ∃ t, tr.actionOccursAt (row "Reveal_Source_APKE" [cls ps]) t ∧ t < time
  · exact .inr leak
  obtain ⟨ex,valid,rfl⟩ := adm.1
  obtain ⟨ep,he,σ,i,finish,rfl,fields⟩ := Execution.fired_of_action valid
    (f := row "Journalist_Received" [cls ej,cls fj,cls nr,cls fs,cls ps,cls m]) seen
  change ep ∈ [(R[35],R[35].actions[2])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨t,record⟩ := registered
  obtain ⟨ep,he,τ,j,issued,_,reg⟩ := Execution.fired_of_action valid record
  change ep ∈ [(R[17],R[17].actions[7])] at he
  obtain rfl := List.mem_singleton.mp he
  have sourceEq : cls (pk (sourceSecret (fr τ "passphrase"))) = cls ps := Option.some.inj (col reg 0)
  have peerEq : cls (msg σ "s_apke_pk") = cls ps := Option.some.inj (col fields 4)
  have auth := authenticated adm.2 valid finish issued (peerEq.trans sourceEq.symm)
  obtain ⟨tag,value⟩ := (show ∃ n, fr τ "passphrase" = .fresh n from issued.sorted ⟨"passphrase",.fresh⟩)
  rw [value] at auth sourceEq
  have quiet : PrivateKeys.Quiet ex.trace .passphrase (.fresh tag) i := by
    intro u before release
    apply leak
    exact ⟨u,sourceEq ▸ release,before⟩
  obtain ⟨ν,u,lt,send,args⟩ := submitted valid issued value finish quiet auth
  have arg (n : Nat) := congrArg (fun xs : List C => xs[n]?) args
  have sender : cls (pk (msg ν "s_apke_sk")) = cls ps := (pkCong (Option.some.inj (arg 0))).trans sourceEq
  have recipient : cls (msg ν "j_eapke_pk") = cls ej := (Option.some.inj (arg 1)).trans (Option.some.inj (col fields 0))
  have info : cls (power (msg ν "k")) = cls fj := (Option.some.inj (arg 4)).trans (Option.some.inj (col fields 1))
  have newsroom : cls (pub ν "NR") = cls nr := (Option.some.inj (arg 3)).trans (Option.some.inj (col fields 2))
  have payload := (parts (Option.some.inj (arg 2))).2
  have fetch : cls (power (msg ν "s_fetching_sk")) = cls fs := (parts payload).1.trans (Option.some.inj (col fields 3))
  have message : cls (fr ν "msg") = cls m := (parts (parts payload).2).2.trans (Option.some.inj (col fields 5))
  apply Or.inl ∘ Or.inl ∘ Or.inl
  refine ⟨fr ν "id", T.built_term SourceKeys.signature.natsyms send.sorted (.var ⟨"id",.fresh⟩) (by decide),
    ((u+1 : Nat) : Rat),?_,Rat.natCast_lt_natCast.mpr (Nat.succ_lt_succ lt)⟩
  change ex.trace.actionOccursAt (row "SourceSubmission" [_,cls fs,cls ps,cls ej,cls fj,cls nr,cls m]) _
  rw [← fetch,← sender,← recipient,← info,← newsroom,← message]
  exact (send.firingAt valid).action R[29].actions[3] (List.getElem_mem ..)

#tamarin_check_axioms proof
end SecureDrop.Agreement_Source
