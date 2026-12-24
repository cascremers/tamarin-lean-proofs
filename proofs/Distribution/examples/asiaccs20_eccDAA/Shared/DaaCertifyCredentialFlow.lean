import Distribution.examples.asiaccs20_eccDAA.Shared.DaaCertifyCredentialOrigins

namespace TPM_DAA_JoinCertify_with_fix_noBSN.JoinSecurity
open Tamarin.Semantics Unforgeable
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

abbrev replyBody (a b s n : M) := pair a (pair b (pair s (pair n (lit "ret_TPM2_Certify"))))
abbrev ReplySafe (H : Run) (msg : M) := ∀ a b s n, msg = replyBody a b s n → SafeField H s
abbrev tail4 (m : M) := atArg 1 (atArg 1 (atArg 1 (atArg 1 m)))
theorem replyOther {H msg} (different : tail4 msg ≠ lit "ret_TPM2_Certify") : ReplySafe H msg := by
  rintro a b s n rfl
  exact (different rfl).elim
theorem hashResponse (H : Run) (l f : M) (parts : List M) : SafeField H (plus l (mul (.app "H_n_2" parts) f)) := by
  intro y r h eq _ _
  have bad : Term.app "H_n_2" parts = mul y r := congrArg (atArg 0) eq
  exact absurd (Term.app.inj bad).1 (by decide)
abbrev goodFour (H : Run) (a b c d : M) := SafeField H a ∧ SafeField H b ∧ SafeField H c ∧ SafeField H d
abbrev pos (xs : List M) (n : Nat) := xs.getD n (lit "missing")

def invariant (H : Run) (name : String) (xs : List M) :=
  let v := pos xs
  match name with
  | "In" | "Out" | "K" => SafeField H (v 0)
  | "Sec" | "In_S" | "Out_S" => ReplySafe H (v 2)
  | "Pk" => ∃ y, v 2 = Term.app "PkY" [y,lit "P2"] ∧ Issuer H y
  | "Ltk" => v 0 = lit "Issuer"
  | "TPM_AES_Key" => SafeField H (v 1)
  | "TPM_DAA_SK" => SafeField H (v 2)
  | "TPM_Generic_DAA_SK" => SafeField H (atArg 0 (atArg 1 (v 1)))
  | "Host_State_06" => SafeField H (v 4)
  | "Host_Org_Creds" => goodFour H (v 3) (v 4) (v 5) (v 6)
  | "Host_Rnd_Creds" => SafeField H (v 3) ∧ goodFour H (v 4) (v 5) (v 6) (v 7)
  | "Host_State_08" | "Host_State_09" => goodFour H (v 4) (v 5) (v 6) (v 7)
  | "Host_State_10" => goodFour H (v 8) (v 9) (v 10) (v 11)
  | _ => True

abbrev Holds (H : Run) (p : GFact FV PV E) := invariant H p.name (p.args.map view)
abbrev Preserves (H : Run) (r : Rule) := ∀ {i σ}, i < H.deadline → Fire H.ex i r σ →
  (∀ p ∈ r.premises, Holds H (p.inst E σ)) → ∀ q ∈ r.conclusions ++ r.actions, Holds H (q.inst E σ)

theorem fieldFirst {H : Run} {x : M} (h : SafeField H x) : SafeField H (reduce "fst" [x]) := by
  change SafeField H (rewriteRoot E[0] (.app "fst" [x]))
  unfold rewriteRoot
  split
  · rename_i yes
    have e : x = pair (yes.choose 0) (yes.choose 1) := (List.cons.inj (Term.app.inj yes.choose_spec).2).1
    rw [e] at h
    exact h.1
  · exact True.intro

theorem fieldLast {H : Run} {x : M} (h : SafeField H x) : SafeField H (reduce "snd" [x]) := by
  change SafeField H (rewriteRoot E[1] (.app "snd" [x]))
  unfold rewriteRoot
  split
  · rename_i yes
    have e : x = pair (yes.choose 0) (yes.choose 1) := (List.cons.inj (Term.app.inj yes.choose_spec).2).1
    rw [e] at h
    exact h.2
  · exact True.intro

theorem fieldAsymmetric {H : Run} {x : M} (h : SafeField H x) (y : M) : SafeField H (reduce "adec" [x,y]) := by
  change SafeField H (rewriteRoot E[2] (.app "adec" [x,y]))
  unfold rewriteRoot
  split
  · rename_i yes
    have e : x = Term.app "aenc" [yes.choose 0,.app "pk" [yes.choose 1]] :=
      (List.cons.inj (Term.app.inj yes.choose_spec).2).1
    rw [e] at h
    exact h
  · exact True.intro

theorem fieldSymmetric {H : Run} {x : M} (h : SafeField H x) (y : M) : SafeField H (reduce "sdec" [x,y]) := by
  change SafeField H (rewriteRoot E[3] (.app "sdec" [x,y]))
  unfold rewriteRoot
  split
  · rename_i yes
    have e : x = Term.app "senc" [yes.choose 0,yes.choose 1] :=
      (List.cons.inj (Term.app.inj yes.choose_spec).2).1
    rw [e] at h
    exact h
  · exact True.intro



end
end TPM_DAA_JoinCertify_with_fix_noBSN.JoinSecurity
