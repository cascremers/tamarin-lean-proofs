import Distribution.examples.idbased.proofs.BP_IBS_0_full_without_secrecy.Theory
import Distribution.examples.idbased.proofs.BP_IBS_0_full_without_secrecy.IdBasedIBS0Presentation
import Distribution.examples.idbased.BP_IBS_0.IdBasedIBS0InitiatorProofs

namespace BP_IBS_0__BPIBS_0_ORACLE_auth_4005
open Tamarin.Semantics IBS0Presentation
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem injectiveagreementInitiatorNoSignReveal_refutation : ¬ injectiveagreementInitiatorNoSignReveal := by
  intro candidate
  apply BP_IBS_0.Initiator.At14.injectiveagreementInitiatorNoSignReveal_refutation
  intro tr adm θ ht
  have h := candidate (traces tr) (admissible adm) θ ((sorted θ.msg).mp ht)
  change Sat B.sig (traces tr) θ injectiveagreementInitiatorNoSignReveal.deep.formula at h
  change Sat A.sig tr θ BP_IBS_0.injectiveagreementInitiatorNoSignReveal.deep.formula
  simp only [BP_IBS_0.injectiveagreementInitiatorNoSignReveal.deep, injectiveagreementInitiatorNoSignReveal.deep, Sat, or_assoc, and_assoc] at h ⊢
  simp only [← domain, modelsAction] at h
  exact h

end BP_IBS_0__BPIBS_0_ORACLE_auth_4005
