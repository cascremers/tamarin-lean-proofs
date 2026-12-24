import Distribution.examples.asiaccs20_eccDAA.QUOTE.TPM_DAA_JoinQuotePCR_with_fix_BSN.DaaQuoteBsnDeductions
import TamarinDyLean.ProtocolProofs.ActionArguments
import Shared.Commands.DaaQuoteProofCommands

namespace TPM_DAA_JoinQuote_with_fix_BSN.QuoteSecurity
open Tamarin.Semantics JoinAlgebra
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

abbrev verification (s b h d : M) : M := .app "calcE_S_quot" [s,b,h,d]
noncomputable abbrev check (s b h d : M) := rewriteRoot E[8] (verification s b h d)

run_cmd DaaQuoteProofCommands.reuse .verification "theorem binds" "variable {ctx" [("E[7]", "E[8]"), ("c d n msg challenge : M", "c d base pseud link n msg challenge : M"), ("commit a b c d (check", "commit a b c d base pseud link (check"), ("packet a b c d msg", "packet a b c d base pseud msg"), ("rfl _ _ _ _ _ _ _ eq.symm", "rfl _ _ _ _ _ _ _ _ _ _ eq.symm")]

private theorem equation (ctx : Context) {i σ} (f : Fire ctx.ex i R[38] σ) (l r : TheoryTerm)
    (dl : l.declared deep.sig = true) (dr : r.declared deep.sig = true)
    (mem : ⟨"Eq",false,[l,r]⟩ ∈ R[38].actions) : norm (l.inst σ) = norm (r.inst σ) := by
  have natSyms : TamarinDyLean.NatSyms deep.sig := by intro h; contradiction
  exact model.sound respects (ctx.adm.2 deep.restrictions[0] (List.getElem_mem ..) ctx.θ ctx.ht
    (tick i) _ (deep.built_term natSyms f.sorted l dl) _ (deep.built_term natSyms f.sorted r dr)
    ((f.firingAt ctx.valid).action _ mem))

noncomputable abbrev basename (σ : GS) : M := .app "BSN" [X σ "basename"]
noncomputable abbrev suppliedPoint (σ : GS) : M := .app "PointG1" [.app "H_p" [X σ "s_2_bar"],X σ "y_2"]
noncomputable abbrev fieldValue (σ : GS) (name : String) := mul (X σ "sl") (X σ name)
noncomputable abbrev challenge (σ : GS) : M := .app "H_n_2" [nonce (X σ "rnd_n_Q"),X σ "h1"]
noncomputable abbrev scalar (σ : GS) := response (X σ "r_cv1") (X σ "h2") (X σ "f")
noncomputable abbrev pseudonym (σ : GS) := mul (X σ "f") (suppliedPoint σ)
noncomputable abbrev payload (σ : GS) : M := .app "quotePCR" [X σ "pcrset",X σ "pcrset_values"]
noncomputable abbrev linkCheck (σ : GS) := reduce "calcL_J_quot"
  [scalar σ,suppliedPoint σ,challenge σ,pseudonym σ]

theorem matchesId (ctx : Context) {i σ} (f : Fire ctx.ex i R[38] σ) :
    tag (X σ "pcr_set") = X σ "pcrset" :=
  equation ctx f R[38].actions[0].args[0] R[38].actions[0].args[1]
    (by decide +kernel) (by decide +kernel) (.head _)

theorem matchesPoint (ctx : Context) {i σ} (f : Fire ctx.ex i R[38] σ) :
    point (basename σ) = suppliedPoint σ :=
  equation ctx f R[38].actions[1].args[0] R[38].actions[1].args[1]
    (by decide +kernel) (by decide +kernel) (.tail _ (.head _))

theorem acceptedHash (ctx : Context) {i σ} (f : Fire ctx.ex i R[38] σ) :
    hash (nonce (X σ "rnd_n_Q"))
      (commit (fieldValue σ "A") (fieldValue σ "B") (fieldValue σ "C") (fieldValue σ "D")
        (basename σ) (pseudonym σ) (linkCheck σ) (check (scalar σ) (fieldValue σ "B") (challenge σ) (fieldValue σ "D")))
      (payload σ) = challenge σ :=
  equation ctx f R[38].actions[4].args[0] R[38].actions[4].args[1]
    (by decide +kernel) (by decide +kernel) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

end TPM_DAA_JoinQuote_with_fix_BSN.QuoteSecurity
