import External._5g_eap_tls.pk_ausf_source.FinishedMessages

namespace «5G_EAP_TLS».KeyConfirmation
open Tamarin.Semantics ConstructorOccurrence «5G_EAP_TLS».Channel «5G_EAP_TLS».SessionKeyBudget «5G_EAP_TLS».SessionKeyOrigin
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private abbrev sites := obligations "hash" FinishedMessages.columns FinishedMessages.rules
abbrev target (k : M) (label : String) := [cls (pair k (lit label))]
abbrev rule : Bool → Rule | false => R[31] | true => R[35]
abbrev origin : Bool → Rule | false => R[30] | true => R[34]
abbrev direction : Bool → String | false => "UE" | true => "SEAF"
abbrev key (network : Bool) (σ : GSubst FV PV) := if network then v σ "Kseaf" else kdf (v σ "Ksession") (v σ "idSN")

/-- The different confirmation labels distinguish the two directions of EAP
key confirmation. A secret network key rules out a public hash construction. -/
theorem source {ex : Exe} (C : Prekey.Context ex) (adm : T.IsAdmissibleTrace ex.trace) (network : Bool) {i σ}
    (recv : Execution.Fired T ex i (rule network) σ) (hidden : C.HiddenUntil i)
    (secret : C.term (v σ "Kseaf") = .secret) :
    ∃ j τ, j < i ∧ Execution.Fired T ex j (origin network) τ ∧ cls (key network τ) = cls (v σ "Kseaf") := by
  classical
  let want := target (v σ "Kseaf") (direction network)
  let guard := exactArgs want
  have ok := FinishedMessages.sound "hash" (by decide) guard
  let p := (rule network).premises[1]'(by cases network <;> decide +kernel)
  have dirty : ¬ Clear guard ok FinishedMessages.columns (p.inst E σ) := by
    cases network
    · exact dirtyAt ok FinishedMessages.columns (p := R[31].premises[1]) (t := R[31].premises[1].args[0])
        (σ := σ) (by decide +kernel) (args := FinishedMessages.operands R[31].premises[1].args[0])
        (by decide +kernel) (decide_eq_true rfl)
    · exact dirtyAt ok FinishedMessages.columns (p := R[35].premises[1]) (t := R[35].premises[1].args[0])
        (σ := σ) (by decide +kernel) (args := FinishedMessages.operands R[35].premises[1].args[0])
        (by decide +kernel) (decide_eq_true rfl)
  obtain ⟨ep,he,τ,j,lt,made,hit⟩ := earlier "hash" guard ok FinishedMessages.columns C.valid recv p (List.getElem_mem ..) dirty
  change ep ∈ [sites[0],sites[1],sites[2],sites[3],sites[4]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · have eq : cls (pair (kdf (v τ "Ksession") (v τ "idSN")) (lit "UE")) = cls (pair (v σ "Kseaf") (lit (direction network))) :=
      Option.some.inj (col (arguments_of_hit hit) 0)
    cases network
    · exact ⟨j,τ,lt,made,(parts eq).1⟩
    · exact (by have := litInj _ _ (parts eq).2; contradiction)
  · exact (CertificateIssuer.unaryNePair "hash" (by decide) (by decide) (by decide) (Option.some.inj (col (arguments_of_hit hit) 0))).elim
  · have eq : cls (pair (v τ "Kseaf") (lit "AUSF")) = cls (pair (v σ "Kseaf") (lit (direction network))) :=
      Option.some.inj (col (arguments_of_hit hit) 0)
    have h := litInj _ _ (parts eq).2
    cases network <;> contradiction
  · have eq : cls (pair (v τ "Kseaf") (lit "SEAF")) = cls (pair (v σ "Kseaf") (lit (direction network))) :=
      Option.some.inj (col (arguments_of_hit hit) 0)
    cases network
    · exact (by have := litInj _ _ (parts eq).2; contradiction)
    · exact ⟨j,τ,lt,made,(parts eq).1⟩
  · have clear := Prekey.premisePublic C adm hidden made (Nat.le_of_lt lt) FinishedMessages.rules[47].premises[0]
      (List.getElem_mem ..) rfl (x := pair (v σ "Kseaf") (lit (direction network))) (arguments_of_hit hit)
    have pub : (C.term (v σ "Kseaf")).Public := clear.1
    rw [secret] at pub
    exact pub.elim

end «5G_EAP_TLS».KeyConfirmation
