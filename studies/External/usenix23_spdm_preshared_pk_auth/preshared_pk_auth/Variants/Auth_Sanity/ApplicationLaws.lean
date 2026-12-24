import External.usenix23_spdm_preshared_pk_auth.preshared_pk_auth.Variants.Auth_Sanity.ApplicationData

namespace spdm_pk_auth.Exchange
open Tamarin.Semantics GroundExecution

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem extend (tail : Steps)
    (run : IsTrace sourceTheory.sig sourceTheory.protocolAndDeductionRules (actionsTrace (witness ++ tail)))
    (share : (positions (witness ++ tail) "OneSharePK").length ≤ 1)
    (cert : (positions (witness ++ tail) "OneCert").length ≤ 1)
    (root : (positions (witness ++ tail) "RootOnce").length ≤ 1)
    (thread : (positions (witness ++ tail) "StartThreadI").length ≤ 1)
    (eq : (positions (witness ++ tail) "Eq").all (· < witness.length) = true)
    (upd : Models sourceTheory.sig (actionsTrace (witness ++ tail)) updateKey.deep)
    (resp : Models sourceTheory.sig (actionsTrace (witness ++ tail)) rep_endSession.deep)
    (init : Models sourceTheory.sig (actionsTrace (witness ++ tail)) init_endSession.deep) :
    sourceTheory.IsAdmissibleTrace (actionsTrace (witness ++ tail)) := by
  refine ⟨run, ?_⟩
  intro r hr
  change r ∈ [OneSharedPK.deep,OneCertificate.deep,SingleRootCert.deep,resetGetVersionInit.deep,
    updateKey.deep,rep_endSession.deep,init_endSession.deep,equality.deep] at hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · intro θ _ i _ j _ t u ⟨a,b⟩
    exact once a b share
  · intro θ _ i _ t u ⟨a,b⟩
    exact once a b cert
  · intro θ _ t u ⟨a,b⟩
    exact once a b root
  · intro θ _ i _ j _ x _ y _ t u ⟨a,b,lt⟩
    have same : t = u := once a b thread
    have before : t < u := lt
    rw [same] at before
    exact False.elim (Rat.lt_irrefl before)
  · exact upd
  · exact resp
  · exact init
  · intro θ ht x hx y hy t seen
    exact eqLaw θ ht x hx y hy t (occurs_in_prefix witness tail eq seen)

theorem noUpdates (tail : Steps)
    (check : (positions (witness ++ tail) "KeyUpdate").all (· < witness.length) = true) :
    Models sourceTheory.sig (actionsTrace (witness ++ tail)) updateKey.deep := by
  intro θ ht tid htid sid hsid x hx y hy t u ⟨a,b,lt⟩
  have same : t = u := twoRows (occurs_in_prefix witness tail check a)
    (occurs_in_prefix witness tail check b) 89 93 m230.term m229.term rfl
    (distinctFreeMessages _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have before : t < u := lt
  rw [same] at before
  exact False.elim (Rat.lt_irrefl before)

private theorem updateOrder {tid : Q} {xs ys zs : List Q} {t u v : Rat}
    (a : event (witness ++ rotation) "KeyUpdate" (tid::xs) t)
    (b : event (witness ++ rotation) "KeyUpdate" (tid::ys) u)
    (c : event (witness ++ rotation) "CurrentKey" (tid::zs) v)
    (lt : t < u) (after : u < v) : False := by
  obtain ⟨i,hi,rfl⟩ := observation_of_occurs List.head? a
  obtain ⟨j,hj,rfl⟩ := observation_of_occurs List.head? b
  obtain ⟨k,hk,rfl⟩ := observation_of_occurs List.head? c
  change (i,some tid) ∈ [(89,some (cls m230.term)),(93,some (cls m229.term)),
    (95,some (cls m229.term)),(99,some (cls m230.term))] at hi
  change (j,some tid) ∈ [(89,some (cls m230.term)),(93,some (cls m229.term)),
    (95,some (cls m229.term)),(99,some (cls m230.term))] at hj
  change (k,some tid) ∈ [(95,some (cls m229.term)),(99,some (cls m230.term))] at hk
  have diff : cls m230.term ≠ cls m229.term :=
    distinctFreeMessages _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have ij : i+1 < j+1 := by exact_mod_cast lt
  have jk : j+1 < k+1 := by exact_mod_cast after
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,Option.some.injEq] at hi hj hk
  grind

theorem rotated : Models sourceTheory.sig (actionsTrace (witness ++ rotation)) updateKey.deep := by
  intro θ _ tid _ sid _ x _ y _ t u ⟨a,b,lt⟩ v ⟨c,after⟩
  exact updateOrder a b c lt after

theorem closedR : Models sourceTheory.sig (actionsTrace (witness ++ closing)) rep_endSession.deep := by
  intro θ _ tid _ sid _ i _ j _ t a ⟨u,b,lt⟩
  obtain ⟨p,hp,tp⟩ := position_of_occurs a
  change p ∈ [98] at hp
  obtain rfl := List.mem_singleton.mp hp
  obtain ⟨q,hq,tq⟩ := observation_of_occurs List.head? b
  obtain ⟨r,hr,_⟩ := observation_of_occurs (fun xs => xs[1]?) a
  change (r,some (cls tid)) ∈ [(98,some (cls m230.term))] at hr
  change (q,some (cls tid)) ∈ [(95,some (cls m229.term)),(98,some (cls m230.term)),(100,some (cls m229.term))] at hq
  have diff : cls m230.term ≠ cls m229.term :=
    distinctFreeMessages _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change t = 99 at tp
  change u = ((q+1 : Nat) : Rat) at tq
  have before : t < u := lt
  rw [tp,tq] at before
  have later : 99 < q+1 := by exact_mod_cast before
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,Option.some.injEq] at hr hq
  grind

theorem closedI : Models sourceTheory.sig (actionsTrace (witness ++ closing)) init_endSession.deep := by
  intro θ _ tid _ sid _ i _ j _ t a ⟨u,b,lt⟩
  obtain ⟨p,hp,tp⟩ := position_of_occurs a
  obtain ⟨q,hq,tq⟩ := position_of_occurs b
  change p ∈ [100] at hp
  change q ∈ [95,98,100] at hq
  change t = ((p+1 : Nat) : Rat) at tp
  change u = ((q+1 : Nat) : Rat) at tq
  have before : t < u := lt
  rw [tp,tq] at before
  have later : p+1 < q+1 := by exact_mod_cast before
  simp at hp hq
  omega

end spdm_pk_auth.Exchange
