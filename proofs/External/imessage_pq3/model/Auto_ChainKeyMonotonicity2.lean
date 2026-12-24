import External.imessage_pq3.model.ChainSubterms

namespace iMessagePQ3.Auto_ChainKeyMonotonicity2
open Tamarin.Semantics RatchetKeys

theorem proof : iMessagePQ3.Auto_ChainKeyMonotonicity2 := by
  intro tr adm θ _ root hr chain _ a _ b _ c _ d _ e _ f _ g _ h _ i _ j _ t seen
  exact (ChainSubterms.order hr (keysLink adm.1 seen)).2

#tamarin_check_axioms proof
end iMessagePQ3.Auto_ChainKeyMonotonicity2
