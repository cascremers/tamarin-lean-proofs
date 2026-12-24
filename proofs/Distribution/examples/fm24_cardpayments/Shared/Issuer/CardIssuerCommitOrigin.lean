import Distribution.examples.fm24_cardpayments.Shared.Issuer.CardIssuerAgreement

namespace C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication
open Tamarin.Semantics IssuerSafety
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def Exception (ex : Exe) (u : Rat) := ∃ a : M, a.Built deep.sig ∧ ∃ k,
  ex.trace.actionOccursAt (row "Honest" [cls a]) u ∧ ex.trace.actionOccursAt (row "Compromise" [cls a]) k

theorem commitCorrespondence {ex u bank peer role t} (valid : Valid ex) (adm : deep.IsAdmissibleTrace ex.trace)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig)
    (seen : ex.trace.actionOccursAt (row "Commit" [cls bank,cls peer,cls (body role t)]) u) :
    (∃ j, ex.trace.actionOccursAt (row "Running" [cls peer,cls bank,cls (body role t)]) j ∧ j < u) ∨ Exception ex u := by
  classical
  obtain ⟨i,σ,fire,rfl,bankEq,txnEq,roleEq⟩ := commitOrigin valid seen
  by_cases leak : Seen ex "Compromise" [cls (F σ "PAN")]
  · obtain ⟨k,leak⟩ := leak
    exact Or.inr ⟨F σ "PAN",deep.built_term (by intro h; contradiction) fire.sorted R[39].actions[5].args[0]
      (by decide +kernel),k,(fire.firingAt valid).action R[39].actions[5] (by decide +kernel),leak⟩
  · left
    obtain ⟨card,terminal⟩ := issuerRuns valid adm θ sorts fire leak
    rw [show cls (body role t) = pair (cls role) (pair (cls (lit "Issuer")) (cls t)) by
      exact (binClass ..).trans (congrArg (pair _) (binClass ..)),bankEq,txnEq]
    rcases roleEq with ⟨r,p⟩ | ⟨r,p⟩ <;> rw [r,p]
    · exact card
    · exact terminal

end C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication
