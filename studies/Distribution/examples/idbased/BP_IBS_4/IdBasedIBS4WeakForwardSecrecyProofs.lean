import Distribution.examples.idbased.BP_IBS_4.Theory
import Distribution.examples.idbased.BP_IBS_4.IdBasedIBS4StrongForwardSecrecyProofs

namespace BP_IBS_4
open Tamarin.Semantics

theorem Weak_Forward_Secrecy_key_proof : Weak_Forward_Secrecy_key := by
  intro tr adm θ ht a ha b hb x hx y hy k hk t commit
  have strong := Strong_Forward_Secrecy_key_proof tr adm θ ht a ha b hb x hx y hy k hk t commit
  rcases strong with secret | a | b | authority
  · exact Or.inl secret
  · exact Or.inr (Or.inr (Or.inl a))
  · exact Or.inr (Or.inr (Or.inr (Or.inl b)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr authority)))

end BP_IBS_4
