import Distribution.examples.idbased.proofs.BP_IBS_3_Full.Theory
import Distribution.examples.idbased.proofs.BP_IBS_3_Full.IdBasedPrintedIBS3EventOrder

namespace BP_IBS_3
open Tamarin.Semantics Signature

theorem injectiveagreementInitiatorNoSignReveal_proof : injectiveagreementInitiatorNoSignReveal := by
  classical
  intro tr adm θ ht a ha b hb k hk t commit
  obtain ⟨ex,ok,rfl⟩ := adm.1
  by_cases ru : ∃ t, ex.trace.actionOccursAt ⟨"Reveal",false,[cls (lit "ID_SIGN"),cls b]⟩ t
  · left; right; exact ru
  by_cases rm : ∃ t, ex.trace.actionOccursAt ⟨"Reveal",false,[cls (lit "PKG"),cls (lit "SIGN")]⟩ t
  · right; exact rm
  have nb : NoUser ex (cls b) := fun _ h => ru ⟨_,h⟩
  have nm : NoMaster ex := fun _ h => rm ⟨_,h⟩
  obtain ⟨time,run,earlier⟩ := earlierI ok adm θ ht commit nb nm
  left; left; left
  refine ⟨time,⟨run,earlier⟩,?_⟩
  rintro ⟨a',_,b',_,t',other,unequal⟩
  obtain ⟨i,σ,j,τ,init,resp,_,_,key,shares,_⟩ := matchI ok adm θ ht commit nb nm
  obtain ⟨l,υ,first,rfl,ka⟩ := commitIAt ok commit
  obtain ⟨m,ρ,second,rfl,kb⟩ := commitIAt ok other
  have il := Exponent.uniqueInitiatorKey ok init resp first shares (key.trans ka.symm)
  have im := Exponent.uniqueInitiatorKey ok init resp second shares (key.trans kb.symm)
  exact unequal (congrArg timeOf (im.symm.trans il))

end BP_IBS_3
