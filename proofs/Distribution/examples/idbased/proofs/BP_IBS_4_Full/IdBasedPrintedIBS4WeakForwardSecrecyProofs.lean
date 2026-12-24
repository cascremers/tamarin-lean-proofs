import Distribution.examples.idbased.proofs.BP_IBS_4_Full.Theory
import Distribution.examples.idbased.proofs.BP_IBS_4_Full.IdBasedPrintedIBS4StrongForwardSecrecyProofs

namespace BP_IBS_4
open Tamarin.Semantics

theorem Weak_Forward_Secrecy_key_proof : Weak_Forward_Secrecy_key := by
  intro tr adm θ ht a ha b hb x hx y hy k hk t commit
  have strong := Strong_Forward_Secrecy_key_proof tr adm θ ht a ha b hb x hx y hy k hk t commit
  rcases strong with ((secret | a) | b) | authority
  · exact Or.inl (Or.inl (Or.inl (Or.inl secret)))
  · exact Or.inl (Or.inl (Or.inr a))
  · exact Or.inl (Or.inr b)
  · exact Or.inr authority

end BP_IBS_4
