import Distribution.examples.features.auto_sources.spore.AS_Modified_RPC.Theory
import Distribution.examples.features.auto_sources.spore.AS_Modified_RPC.BeyondASModifiedRPCAutoSrcProofs

namespace ModifiedAndrewSecureRPC

/-- Injective initiator agreement implies the previously refuted non-injective statement. -/
theorem injectiveagreement_A_refutation : ¬ injectiveagreement_A := by
  intro injective
  apply noninjectiveagreement_A_refutation
  intro tr hr lin res A B t i commit
  rcases injective tr hr lin res A B t i commit with ⟨j,run,lt,_⟩ | rev
  · exact .inl ⟨j,run,lt⟩
  · exact .inr rev

end ModifiedAndrewSecureRPC
