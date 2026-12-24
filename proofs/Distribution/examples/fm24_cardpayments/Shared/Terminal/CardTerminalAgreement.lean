import Distribution.examples.fm24_cardpayments.Shared.Terminal.CardTerminalResponseHistory
import Distribution.examples.fm24_cardpayments.Shared.Issuer.CardIssuerInjectivity

namespace C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication
open Tamarin.Semantics IssuerSafety
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

/-- The card emits its terminal-facing and issuer-facing events at the same step. -/
theorem facingTerminal {ex u pan bank} (valid : Valid ex) (t : M)
    (seen : ex.trace.actionOccursAt (row "Running" [pan,bank,tags "Card" "Issuer" (cls t)]) u) :
    ex.trace.actionOccursAt (row "Running" [pan,cls (lit "Terminal"),tags "Card" "Terminal" (cls t)]) u := by
  obtain ⟨ep,he,σ,i,fire,rfl,same⟩ := Execution.fired_of_action valid seen
  change ep ∈ [(R[24],R[24].actions[1]),(R[24],R[24].actions[2]),(R[25],R[25].actions[1]),(R[25],R[25].actions[2]),
    (R[26],R[26].actions[1]),(R[27],R[27].actions[1]),(R[37],R[37].actions[1]),(R[38],R[38].actions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    have ⟨panEq,rest⟩ := List.cons.inj (congrArg Fact.args same)
    have msg := (List.cons.inj (List.cons.inj rest).2).1
    have source := (pairEq ((rawTags _ _ _).symm.trans msg))
    first
      | exact (publicApart "Terminal".toUTF8 "Issuer".toUTF8 (by decide +kernel) (pairEq source.2).1).elim
      | exact (publicApart "Terminal".toUTF8 "Card".toUTF8 (by decide +kernel) source.1).elim
      | exact (publicApart "Issuer".toUTF8 "Card".toUTF8 (by decide +kernel) source.1).elim
      | skip
  all_goals
    have txEq := (pairEq source.2).2
    rw [← panEq,← txEq]
    first
      | exact (rawTags ..) ▸ (fire.firingAt valid).action R[24].actions[1] (by decide +kernel)
      | exact (rawTags ..) ▸ (fire.firingAt valid).action R[25].actions[1] (by decide +kernel)

theorem acceptRuns {ex i σ} (valid : Valid ex) (adm : deep.IsAdmissibleTrace ex.trace)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig) (terminal : Fire ex i R[32] σ)
    (quiet : ¬ Seen ex "Compromise" [cls (F σ "PAN")]) :
    (∃ j, ex.trace.actionOccursAt (row "Running" [cls (F σ "PAN"),cls (lit "Terminal"),
      tags "Card" "Terminal" (cls (acceptTx σ))]) j ∧ j < tick i) ∧
    (∃ j, ex.trace.actionOccursAt (row "Running" [cls (Pub σ "Issuer"),cls (Pub σ "Terminal"),
      tags "Issuer" "Terminal" (cls (acceptTx σ))]) j ∧ j < tick i) := by
  obtain ⟨k,lt,τ,issuer,bank,term,_,same⟩ := responseOrigin valid terminal
  have pan : cls (F σ "PAN") = cls (F τ "PAN") := (rawParts same).1
  obtain ⟨⟨j,run,jlt⟩,_⟩ := issuerRuns valid adm θ sorts issuer (pan ▸ quiet)
  obtain ⟨n,proc,nlt⟩ := issuerProcessing valid issuer
  rw [pan,same,bank,term]
  exact ⟨⟨j,facingTerminal valid (commitTx τ) run,Std.lt_trans jlt (earlierTick lt)⟩,⟨n,proc,Std.lt_trans nlt (earlierTick lt)⟩⟩

end C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication
