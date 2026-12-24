import Distribution.examples.idbased.proofs.BP_IBS_4_Full.Theory
import Distribution.examples.idbased.proofs.BP_IBS_4_Full.IdBasedPrintedIBS4ResponderUniqueness

namespace BP_IBS_4
open Tamarin.Semantics Signature Signature.Exponent

theorem injectiveagreementResponderNoSignReveal_proof : injectiveagreementResponderNoSignReveal := by
  classical
  intro tr adm θ ht a ha b hb k hk t commit
  obtain ⟨ex,ok,rfl⟩ := adm.1
  by_cases ra : ∃ t, ex.trace.actionOccursAt ⟨"Reveal",false,[cls (lit "ID_SIGN"),cls a]⟩ t
  · left; left; right; exact ra
  by_cases rb : ∃ t, ex.trace.actionOccursAt ⟨"Reveal",false,[cls (lit "ID_SIGN"),cls b]⟩ t
  · left; right; exact rb
  by_cases rm : ∃ t, ex.trace.actionOccursAt ⟨"Reveal",false,[cls (lit "PKG"),cls (lit "SIGN")]⟩ t
  · right; exact rm
  have na : NoUser ex (cls a) := fun _ h => ra ⟨_,h⟩
  have nb : NoUser ex (cls b) := fun _ h => rb ⟨_,h⟩
  have nm : NoMaster ex := fun _ h => rm ⟨_,h⟩
  obtain ⟨time,run,earlier⟩ := earlierR ok adm θ ht commit na nb nm
  left; left; left
  refine ⟨time,⟨run,earlier⟩,?_⟩
  rintro ⟨a',_,b',_,t',other,unequal⟩
  obtain ⟨i,σ,init,_,identity,ki⟩ := runIAt ok run
  have signed := verified8 ok adm θ ht init (identity.symm ▸ na) nm
  rcases signed with ⟨j,τ,resp,_,sig⟩ | ⟨j,τ,resp,_,sig⟩
  · exact rolesDistinct (fields sig).1
  have reply := (fields (fields (fields sig).2).2).1
  obtain ⟨tag,fresh⟩ := resp.sorted ⟨"b",.fresh⟩
  change F τ "b" = .fresh tag at fresh
  have shareOfCommit {l υ} (finish : Fire ex l R[9] υ) (key : cls (V υ "key") = cls k) :
      cls (V υ "resp_share") = cls (share (.fresh tag)) := by
    obtain ⟨m,ρ,start,shareEq,startKey⟩ := startR ok finish
    have same := responderShareOfKey ok init resp start reply (ki.trans (startKey.trans key).symm)
    have transport : cls (share (F ρ "b")) = cls (share (F τ "b")) := by
      unfold share
      simp only [← binaryClass,same]
    exact shareEq.symm.trans (transport.trans (congrArg (fun x => cls (share x)) fresh))
  obtain ⟨l,υ,left,rfl,ka⟩ := commitRAt ok commit
  obtain ⟨m,ρ,right,rfl,kb⟩ := commitRAt ok other
  exact unequal (congrArg timeOf (uniqueR ok right left (shareOfCommit right kb) (shareOfCommit left ka)))

end BP_IBS_4
