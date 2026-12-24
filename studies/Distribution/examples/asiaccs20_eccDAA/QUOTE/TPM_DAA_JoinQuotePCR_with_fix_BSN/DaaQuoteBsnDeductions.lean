import Distribution.examples.asiaccs20_eccDAA.QUOTE.TPM_DAA_JoinQuotePCR_with_fix_BSN.DaaQuoteBsnInvariant
import Shared.Commands.DaaQuoteProofCommands

namespace TPM_DAA_JoinQuote_with_fix_BSN.QuoteSecurity
open Tamarin.Semantics JoinAlgebra
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem exported (ctx : Context) {r : Rule}
    (hr : r ∈ [R[37], R[38], R[39], R[40]]) : Preserves ctx r := by
  intro i σ f pre q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals repeat' first
    | exact (List.not_mem_nil h).elim
    | obtain rfl | h := List.mem_cons.mp h
    | exact True.intro
  · have fromTpm := pre _ (.head _)
    have ready := pre _ (.tail _ (.head _))
    let t := tag (F σ "pcr_set")
    let payload : M := .app "quotePCR" [t,X σ "pcrset_values"]
    let n := nonce (X σ "rnd_n_Q")
    let scalar := response (X σ "r_cv1") (X σ "h2") (X σ "f")
    have reply : Reply ctx (P σ "PS") (P σ "AS") t payload scalar n := fromTpm.1.2 rfl
    have sent := event (ctx := ctx) (i := i) "Host_Sends_Quote" (R[37].actions[1].inst E σ).args
      ((f.firingAt ctx.valid).action _ (.tail _ (.head _)))
    have valid : Safe ctx scalar := authentic reply ready.1 ready.2.1 ⟨tick i,sent⟩
    have creds := ready.2.2.2
    exact ⟨True.intro,True.intro,creds.1,creds.2.1,creds.2.2.1,creds.2.2.2,
      True.intro,other ctx "PointG1" _,True.intro,True.intro,valid,True.intro,True.intro⟩

run_cmd do
  DaaQuoteProofCommands.reuse .deductions "theorem operations" "theorem functions"
    [(DaaQuoteProofCommands.rules 39 12, DaaQuoteProofCommands.rules 41 12)]

theorem functions (ctx : Context) {r : Rule}
    (hr : r ∈ [R[53], R[54], R[55], R[56], R[57], R[58], R[59], R[60], R[61], R[62], R[63], R[64], R[65], R[66], R[67], R[68], R[69], R[70], R[71], R[72], R[73], R[74], R[75], R[76], R[77], R[78], R[79], R[80], R[81], R[82], R[83], R[84], R[85], R[86], R[87], R[88], R[89], R[90], R[91], R[92], R[93], R[94], R[95], R[96], R[97], freshRule]) :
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
  · change Safe ctx (rewriteRoot E[8] _)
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
  · change Safe ctx (rewriteRoot E[9] _)
    unfold rewriteRoot
    split <;> exact True.intro
  · change Safe ctx (rewriteRoot E[10] _)
    unfold rewriteRoot
    split <;> exact True.intro
  · change Safe ctx (rewriteRoot E[11] _)
    unfold rewriteRoot
    split <;> exact True.intro
  · change Safe ctx (rewriteRoot E[12] _)
    unfold rewriteRoot
    split <;> exact True.intro

run_cmd do
  DaaQuoteProofCommands.reuse .deductions "theorem preserves" "end TPM"
    [(DaaQuoteProofCommands.rules 51 45, DaaQuoteProofCommands.rules 53 45),
     (DaaQuoteProofCommands.rules 39 12, DaaQuoteProofCommands.rules 41 12),
     (DaaQuoteProofCommands.rules 37 2, DaaQuoteProofCommands.rules 37 4)]

end TPM_DAA_JoinQuote_with_fix_BSN.QuoteSecurity
