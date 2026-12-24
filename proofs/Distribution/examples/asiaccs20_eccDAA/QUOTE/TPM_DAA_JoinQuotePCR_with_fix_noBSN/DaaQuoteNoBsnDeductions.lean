import Distribution.examples.asiaccs20_eccDAA.QUOTE.TPM_DAA_JoinQuotePCR_with_fix_noBSN.DaaQuoteNoBsnInvariant

namespace TPM_DAA_JoinQuote_with_fix_noBSN.Unforgeable
open Tamarin.Semantics
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem exported (ctx : Context) {r : Rule}
    (hr : r ∈ [R[37], R[38]]) :
    Preserves ctx r := by
  intro i σ f pre q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl
  all_goals repeat' first
    | exact (List.not_mem_nil h).elim
    | obtain rfl | h := List.mem_cons.mp h
    | exact True.intro
  · have a := (pre _ (.head _))
    have b := (pre _ (.tail _ (.head _)))
    have seen := event (ctx := ctx) (i := i) "Host_Sends_Quote" (R[37].actions[1].inst E σ).args
      ((f.firingAt ctx.valid).action _ (.tail _ (.head _)))
    have bs : Term.app "BSN" [X σ "basename"] = bottom := b.2.2.1
    change Act ctx.ex "Host_Sends_Quote" [_,_,_,(Term.app "pair" [(Term.app "Pcr_Set" [(F σ "pcr_set")]),(Term.app "pair" [(Term.app "BSN" [(X σ "basename")]),(Term.app "pair" [(Term.app "multp" [(X σ "sl"),(X σ "A")]),(Term.app "pair" [(Term.app "multp" [(X σ "sl"),(X σ "B")]),(Term.app "pair" [(Term.app "multp" [(X σ "sl"),(X σ "C")]),(Term.app "pair" [(Term.app "multp" [(X σ "sl"),(X σ "D")]),(Term.app "pair" [(Term.app "quotePCR" [(Term.app "Pcr_Set" [(F σ "pcr_set")]),(X σ "pcrset_values")]),(Term.app "pair" [(Term.app "H_n_2" [(Term.app "Nonce" [(X σ "rnd_n_Q")]),(Term.app "H_k_2" [(X σ "small_c"),(Term.app "H_6" [(Term.app "quotePCR" [(Term.app "Pcr_Set" [(F σ "pcr_set")]),(X σ "pcrset_values")])])])]),(Term.app "pair" [(Term.app "plus" [(X σ "r_cv1"),(Term.app "multp" [(X σ "h2"),(X σ "f")])]),(Term.app "pair" [(Term.app "Nonce" [(X σ "rnd_n_Q")]),(lit "pcr_data")])])])])])])])])])])] (tick i) at seen
    rw [bs] at seen
    let payload : M := (Term.app "quotePCR" [(Term.app "Pcr_Set" [(F σ "pcr_set")]),(X σ "pcrset_values")])
    let n := (nonce (X σ "rnd_n_Q"))
    have reply : Reply ctx (P σ "PS") (P σ "AS") (Term.app "Pcr_Set" [(F σ "pcr_set")]) payload
        (response (X σ "r_cv1") (X σ "h2") (X σ "f")) n := a.1.2 rfl
    have ok : Safe ctx (response (X σ "r_cv1") (X σ "h2") (X σ "f")) :=
      authentic reply b.1 b.2.1 ⟨tick i,seen⟩
    have creds := b.2.2.2
    exact ⟨True.intro,True.intro,creds.1,creds.2.1,creds.2.2.1,creds.2.2.2,True.intro,True.intro,ok,True.intro,True.intro⟩

theorem operations (ctx : Context) {r : Rule}
    (hr : r ∈ [R[39], R[40], R[41], R[42], R[43], R[44], R[45], R[46], R[47], R[48], R[49], R[50]]) :
    Preserves ctx r := by
  intro i σ f pre q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals repeat' first
    | exact (List.not_mem_nil h).elim
    | obtain rfl | h := List.mem_cons.mp h
    | exact True.intro
  · have a := (pre _ (.head _))
    exact a
  · have a := (pre _ (.head _))
    exact a
  · have a := (pre _ (.head _))
    exact a
  · exact freshSafe (ctx := ctx) f "x" (.head _) (by decide +kernel)
  · obtain ⟨p,hp⟩ := f.sorted ⟨"x",.pub⟩
    change Safe ctx (norm (Pub σ "x"))
    unfold Pub
    rw [hp]
    exact True.intro
  · exact ⟨(pre _ (.head _)),(pre _ (.tail _ (.head _)))⟩
  · exact splitFirst (x := X σ "x1") (pre _ (.head _))
  · exact splitLast (x := X σ "x1") (pre _ (.head _))
  · have a := (pre _ (.head _))
    exact a
  · exact asymmetric (x := X σ "x1") (pre _ (.head _)) (X σ "x2")
  · have a := (pre _ (.head _))
    exact a
  · exact symmetric (x := X σ "x1") (pre _ (.head _)) (X σ "x2")

theorem functions (ctx : Context) {r : Rule}
    (hr : r ∈ [R[51], R[52], R[53], R[54], R[55], R[56], R[57], R[58], R[59], R[60], R[61], R[62], R[63], R[64], R[65], R[66], R[67], R[68], R[69], R[70], R[71], R[72], R[73], R[74], R[75], R[76], R[77], R[78], R[79], R[80], R[81], R[82], R[83], R[84], R[85], R[86], R[87], R[88], R[89], R[90], R[91], R[92], R[93], R[94], R[95], freshRule]) :
    Preserves ctx r := by
  intro i σ f pre q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals repeat' first
    | exact (List.not_mem_nil h).elim
    | obtain rfl | h := List.mem_cons.mp h
    | exact True.intro
  · exact safeMul (y := X σ "x2") (X σ "x1") (pre _ (.tail _ (.head _)))
  · exact safePlus (y := X σ "x2") (X σ "x1") (pre _ (.tail _ (.head _)))
  · change Safe ctx (rewriteRoot E[4] _)
    unfold rewriteRoot
    split <;> exact True.intro
  · change Safe ctx (rewriteRoot E[7] _)
    unfold rewriteRoot
    split <;> exact True.intro
  · change Safe ctx (rewriteRoot E[5] _)
    unfold rewriteRoot
    split <;> exact True.intro
  · change Safe ctx (rewriteRoot E[6] _)
    unfold rewriteRoot
    split <;> exact True.intro
  · change Safe ctx (rewriteRoot E[8] _)
    unfold rewriteRoot
    split <;> exact True.intro
  · change Safe ctx (rewriteRoot E[9] _)
    unfold rewriteRoot
    split <;> exact True.intro
  · change Safe ctx (rewriteRoot E[10] _)
    unfold rewriteRoot
    split <;> exact True.intro
  · change Safe ctx (rewriteRoot E[11] _)
    unfold rewriteRoot
    split <;> exact True.intro


theorem preserves (ctx : Context) {r : Rule} (hr : r ∈ R ++ [freshRule]) : Preserves ctx r := by
  change r ∈ ([R[0], R[1], R[2], R[3], R[4], R[5], R[6], R[7], R[8], R[9], R[10], R[11], R[12]] ++
    [R[13], R[14], R[15], R[16], R[17], R[18], R[19], R[20], R[21], R[22], R[23], R[24], R[25], R[26], R[27], R[28]] ++
    [R[29], R[30], R[31], R[32], R[33], R[34]] ++
    [R[35], R[36]] ++
    [R[37], R[38]] ++
    [R[39], R[40], R[41], R[42], R[43], R[44], R[45], R[46], R[47], R[48], R[49], R[50]] ++
    [R[51], R[52], R[53], R[54], R[55], R[56], R[57], R[58], R[59], R[60], R[61], R[62], R[63], R[64], R[65], R[66], R[67], R[68], R[69], R[70], R[71], R[72], R[73], R[74], R[75], R[76], R[77], R[78], R[79], R[80], R[81], R[82], R[83], R[84], R[85], R[86], R[87], R[88], R[89], R[90], R[91], R[92], R[93], R[94], R[95], freshRule]) at hr
  simp only [List.mem_append] at hr
  rcases hr with (((((a | a) | a) | a) | a) | a) | a
  · exact platform ctx a
  · exact enrolment ctx a
  · exact randomization ctx a
  · exact request ctx a
  · exact exported ctx a
  · exact operations ctx a
  · exact functions ctx a

theorem received (ctx : Context) {i σ} (f : Fire ctx.ex i R[38] σ) :
    HoldsAt ctx (R[38].premises[0].inst E σ) :=
  Execution.Fired.premise_invariant (T := deep) ctx.valid (HoldsAt ctx)
    (fun fire hr => preserves ctx hr fire) f _ (.head _)

end TPM_DAA_JoinQuote_with_fix_noBSN.Unforgeable
