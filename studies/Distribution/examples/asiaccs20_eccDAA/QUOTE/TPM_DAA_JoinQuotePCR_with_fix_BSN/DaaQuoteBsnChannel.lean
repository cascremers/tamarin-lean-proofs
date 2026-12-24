import Distribution.examples.asiaccs20_eccDAA.QUOTE.TPM_DAA_JoinQuotePCR_with_fix_BSN.DaaQuoteBsnIssuerParticipationProofs
import Shared.Commands.DaaQuoteProofCommands

namespace TPM_DAA_JoinQuote_with_fix_BSN.QuoteSecurity
open Tamarin.Semantics JoinAlgebra
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

run_cmd DaaQuoteProofCommands.reuse .identity "structure Context" "theorem clean"

run_cmd DaaQuoteProofCommands.reuse .identity "theorem sameNonce" "end TPM" [("restrictions[4]","restrictions[5]"),("restrictions[3]","restrictions[4]"),("restrictions[2]","restrictions[3]")]

run_cmd DaaQuoteProofCommands.reuse .channel "abbrev pair" "abbrev bottom"

run_cmd DaaQuoteProofCommands.reuse .channel "abbrev response" "abbrev commit"

abbrev point (bsn : M) : M :=
  .app "PointG1" [.app "H_p" [.app "F1" [bsn]],.app "F2" [bsn]]

abbrev commit (a b c d bsn pseud l e : M) : M :=
  .app "H_k_9" [lit "pcr_data",a,b,c,d,point bsn,pseud,l,e]

run_cmd DaaQuoteProofCommands.reuse .channel "abbrev hash" "theorem oneRequest" [("X \u03c3 \"pcr_set\"", "F \u03c3 \"pcr_set\"")]

/-- The requesting host generates the PCR identifier at this step. -/
theorem oneRequest (f : Fire ctx.ex i R[35] σ) (g : Fire ctx.ex j R[35] τ)
    (same : tag (F σ "pcr_set") = tag (F τ "pcr_set")) : i = j := by
  have eq := (List.cons.inj (Term.app.inj same).2).1
  have cls : Q (Fr σ "pcr_set") = Q (Fr τ "pcr_set") :=
    (classNorm _).symm.trans ((congrArg Q eq).trans (classNorm _))
  apply ctx.ex.fresh_consumers_unique ctx.valid (fun rr hr p hp => bne_iff_ne.mp
    (List.all_eq_true.mp (List.all_eq_true.mp clean rr hr) p hp)) (Q (Fr σ "pcr_set")) f.within g.within
  · rw [f.same]; exact .tail _ (.head _)
  · rw [cls,g.same]; exact .tail _ (.head _)

run_cmd DaaQuoteProofCommands.reuse .channel "theorem agree" "end TPM"

end TPM_DAA_JoinQuote_with_fix_BSN.QuoteSecurity
