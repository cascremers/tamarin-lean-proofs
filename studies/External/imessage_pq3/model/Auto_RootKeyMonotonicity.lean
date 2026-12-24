import External.imessage_pq3.model.RootInterval

namespace iMessagePQ3.Auto_RootKeyMonotonicity

theorem proof : iMessagePQ3.Auto_RootKeyMonotonicity := by
  intro tr adm θ _ id _ li1 _ li2 _ me1 _ me2 _ them1 _ them2 _ a1 _ a2 _ b1 _ b2 _ c1 _ c2 _ d1 _ d2 _ e1 _ e2 _ f1 _ f2 _ g1 _ g2 _ h1 _ h2 _ i1 _ i2 _ rk1 hr rk2 _ j1 _ j2 _ k1 _ k2 _ t1 t2 ⟨first,used,last,used',lt⟩
  obtain ⟨_,growth,_⟩ := RootInterval.ordered adm.1 lt first used last used'
  exact RootGrowth.order hr growth

#tamarin_check_axioms proof
end iMessagePQ3.Auto_RootKeyMonotonicity
