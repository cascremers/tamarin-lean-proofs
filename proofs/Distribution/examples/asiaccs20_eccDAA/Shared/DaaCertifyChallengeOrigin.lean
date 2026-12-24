import Distribution.examples.asiaccs20_eccDAA.Shared.DaaCertifyPlatformKeys
import Distribution.examples.asiaccs20_eccDAA.Shared.DaaCertifyCredentialFlow

namespace TPM_DAA_JoinCertify_with_fix_noBSN.JoinSecurity
open Tamarin.Semantics Unforgeable
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

abbrev AuthChallenge (ctx : Context) (h : M) := ∀ n a b c str,
  h = .app "H_n_2" [n,.app "H_k_1" [.app "H_k_4" [a,b,c,str]]] → Device ctx.ex (tpm ctx) (headerKey str)

theorem attested {ctx : Context} {h} (dev : Device ctx.ex (tpm ctx) (challengeKey h)) : AuthChallenge ctx h := by
  rintro n a b c str rfl
  exact dev

theorem createdFor {ctx : Context} {ps k x} (reg : Created ctx.ex ps k x) (eq : x = secret ctx) :
    ps = tpm ctx ∧ k = pke ctx := by
  obtain ⟨i,σ,f,rfl,rfl,rfl⟩ := reg
  have same := sameNonce (ctx := ctx) f "f" (.tail _ (.tail _ (.head _))) eq
  let col := fun i (g : GroundRuleInstance FV PV E) =>
    view ((g.actions[1]?.map Fact.args).getD [] |>.getD i (Q (lit "missing")))
  exact ⟨congrArg (col 0) same,congrArg (col 2) same⟩

def ChallengeSafe (ctx : Context) : M → Prop
  | .fresh x => Term.fresh x ≠ secret ctx
  | .app "pair" [x,y] => ChallengeSafe ctx x ∧ ChallengeSafe ctx y
  | .app "aenc" [x,_] | .app "senc" [x,_] => ChallengeSafe ctx x
  | .app "multp" [_,x] => x ≠ secret ctx
  | .app "plus" [_,.app "multp" [h,f]] => f = secret ctx → AuthChallenge ctx h
  | _ => True

variable {ctx : Context}

theorem challengeNonsecret {x : M} (h : ChallengeSafe ctx x) : x ≠ secret ctx := by
  intro eq
  obtain ⟨n,hf⟩ := known ctx
  rw [eq,hf] at h
  exact h hf.symm

theorem challengeMul {y : M} (x : M) (h : ChallengeSafe ctx y) : ChallengeSafe ctx (mul x y) :=
  challengeNonsecret h

theorem challengePlus {y : M} (x : M) (h : ChallengeSafe ctx y) : ChallengeSafe ctx (plus x y) := by
  by_cases shape : ∃ a b, y = mul a b
  · obtain ⟨a,b,rfl⟩ := shape
    exact fun eq => (h eq).elim
  · unfold plus
    rw [ChallengeSafe]
    all_goals try exact True.intro
    all_goals try (intros; exact absurd (Term.app.inj (by assumption)).1 (by decide +kernel))
    · intros; contradiction
    · intro r a b eq
      exact shape ⟨a,b,(List.cons.inj (List.cons.inj (Term.app.inj eq).2).2).1⟩

theorem challengeFresh {i σ rule} (fire : Fire ctx.ex i rule σ) (s : String)
    (fr : ⟨"Fr",false,[Q (Fr σ s)]⟩ ∈ (rule.inst E σ).premises)
    (different : (rule.actions[1]?.map Fact.name) ≠ some "DeriveDAAKey") :
    ChallengeSafe ctx (F σ s) := by
  obtain ⟨n,hn⟩ := atom (ctx := ctx) fire s
  rw [hn]
  intro eq
  have same := sameNonce (ctx := ctx) fire s fr (hn.trans eq)
  have both := congrArg (fun r : GroundRuleInstance FV PV E => r.actions[1]?.map Fact.name) same
  apply different
  change ((rule.actions.map (Fact.inst E σ))[1]?.map Fact.name) = some "DeriveDAAKey" at both
  simpa only [List.getElem?_map,Option.map_map,Function.comp_def,Fact.inst] using both

theorem challengeFirst {x : M} (h : ChallengeSafe ctx x) : ChallengeSafe ctx (reduce "fst" [x]) := by
  change ChallengeSafe ctx (rewriteRoot E[0] (.app "fst" [x]))
  unfold rewriteRoot
  split
  · rename_i yes
    have e : x = pair (yes.choose 0) (yes.choose 1) := (List.cons.inj (Term.app.inj yes.choose_spec).2).1
    rw [e] at h
    exact h.1
  · exact True.intro

theorem challengeLast {x : M} (h : ChallengeSafe ctx x) : ChallengeSafe ctx (reduce "snd" [x]) := by
  change ChallengeSafe ctx (rewriteRoot E[1] (.app "snd" [x]))
  unfold rewriteRoot
  split
  · rename_i yes
    have e : x = pair (yes.choose 0) (yes.choose 1) := (List.cons.inj (Term.app.inj yes.choose_spec).2).1
    rw [e] at h
    exact h.2
  · exact True.intro

theorem challengeAdec {x : M} (h : ChallengeSafe ctx x) (y : M) : ChallengeSafe ctx (reduce "adec" [x,y]) := by
  change ChallengeSafe ctx (rewriteRoot E[2] (.app "adec" [x,y]))
  unfold rewriteRoot
  split
  · rename_i yes
    have e : x = Term.app "aenc" [yes.choose 0,.app "pk" [yes.choose 1]] :=
      (List.cons.inj (Term.app.inj yes.choose_spec).2).1
    rw [e] at h
    exact h
  · exact True.intro

theorem challengeSdec {x : M} (h : ChallengeSafe ctx x) (y : M) : ChallengeSafe ctx (reduce "sdec" [x,y]) := by
  change ChallengeSafe ctx (rewriteRoot E[3] (.app "sdec" [x,y]))
  unfold rewriteRoot
  split
  · rename_i yes
    have e : x = Term.app "senc" [yes.choose 0,yes.choose 1] :=
      (List.cons.inj (Term.app.inj yes.choose_spec).2).1
    rw [e] at h
    exact h
  · exact True.intro


abbrev ValidReply (ctx : Context) (m : M) := ∀ a b s n, m = replyBody a b s n → ChallengeSafe ctx s
theorem differentReply {ctx msg} (different : tail4 msg ≠ lit "ret_TPM2_Certify") : ValidReply ctx msg := by
  rintro a b s n rfl
  exact (different rfl).elim
theorem certResponse (ctx : Context) (l f n : M) (parts : List M) :
    ChallengeSafe ctx (response l (.app "H_n_2" [n,.app "H_k_2" parts]) f) := by
  intro _ z a b c str eq
  have impossible : Term.app "H_k_2" parts = Term.app "H_k_1" [Term.app "H_k_4" [a,b,c,str]] := congrArg (atArg 1) eq
  exact absurd (Term.app.inj impossible).1 (by decide)

abbrev ProtectedFour (ctx : Context) (a b c d : M) :=
  ChallengeSafe ctx a ∧ ChallengeSafe ctx b ∧ ChallengeSafe ctx c ∧ ChallengeSafe ctx d

def messageInfo (ctx : Context) (name : String) (xs : List M) :=
  let v := pos xs
  match name with
  | "In" | "Out" | "K" => ChallengeSafe ctx (v 0)
  | "Sec" | "In_S" | "Out_S" => ValidReply ctx (v 2)
  | "Ltk" => ChallengeSafe ctx (v 1) ∧ ChallengeSafe ctx (v 2)
  | "TPM_AES_Key" => ChallengeSafe ctx (v 1)
  | "TPM_Generic_DAA_SK" => ChallengeSafe ctx (atArg 0 (atArg 1 (v 1)))
  | "Host_State_06" => ChallengeSafe ctx (v 4)
  | "Host_Org_Creds" => ProtectedFour ctx (v 3) (v 4) (v 5) (v 6)
  | "Host_Rnd_Creds" => ChallengeSafe ctx (v 3) ∧ ProtectedFour ctx (v 4) (v 5) (v 6) (v 7)
  | "Host_State_08" | "Host_State_09" => ProtectedFour ctx (v 4) (v 5) (v 6) (v 7)
  | "Host_State_10" => ProtectedFour ctx (v 8) (v 9) (v 10) (v 11)
  | _ => True

abbrev HasChallenge (ctx : Context) (p : GFact FV PV E) := messageInfo ctx p.name (p.args.map view)
abbrev ChallengeStep (ctx : Context) (r : Rule) := ∀ {i σ}, Fire ctx.ex i r σ →
  (∀ p ∈ r.premises, HasChallenge ctx (p.inst E σ)) → ∀ q ∈ r.conclusions ++ r.actions, HasChallenge ctx (q.inst E σ)

abbrev runOf (ctx : Context) : Run := ⟨ctx.ex.seq.length,ctx.ex,ctx.valid,ctx.adm,ctx.θ,ctx.ht⟩

theorem challengeAtExport {ctx : Context} {i σ} (step : Fire ctx.ex i R[23] σ) :
    ChallengeSafe ctx (response (X σ "r_cv") (.app "H_n_2" [nonce (X σ "n_J"),X σ "p_tpm"]) (X σ "f")) := by
  intro eq
  obtain ⟨k,reg,dev⟩ := platformPremises (runOf ctx) step _ (.head _)
  have ps := (createdFor (ctx := ctx) reg eq).1
  apply attested
  rw [← ps]
  exact dev

theorem ddaUnrevealed {ctx : Context} {i σ} (step : Fire ctx.ex i R[12] σ) : ChallengeSafe ctx (F σ "f") := by
  have pre := platformPremises (runOf ctx) step _ (.head _)
  obtain ⟨_,reg⟩ := pre
  obtain ⟨n,h⟩ := atom (ctx := ctx) step "f"
  rw [h]
  intro eq
  have pk := (createdFor (ctx := ctx) reg (h.trans eq)).2
  have seen := event (ctx := ctx) (i := i) "KeyReveal" (R[12].actions[1].inst E σ).args
    ((step.firingAt ctx.valid).action _ (.tail _ (.head _)))
  change Act ctx.ex "KeyReveal" [lit "TPM_DAAReveal_pke",ek (F σ "TPM_EK_Seed")] (tick i) at seen
  change ek (F σ "TPM_EK_Seed") = pke ctx at pk
  rw [pk] at seen
  exact ctx.secure _ seen

end
end TPM_DAA_JoinCertify_with_fix_noBSN.JoinSecurity
