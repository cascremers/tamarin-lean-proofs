import External.usenix23_spdm_preshared_pk_auth.preshared_pk_auth.Variants.Auth_Sanity.Exchange
import TamarinDyLean.ProtocolProofs.GroundObservations

namespace spdm_pk_auth.Exchange
open Tamarin.Semantics GroundExecution

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

abbrev Steps := List (Application sourceTheory)
abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
abbrev Q := MsgE FV PV sourceTheory.sig.equations
abbrev event (steps : Steps) (label : String) (xs : List Q) (t : Rat) :=
  (actionsTrace steps).actionOccursAt ⟨label,false,xs⟩ t

theorem once {steps : Steps} {name : String} {xs ys : List Q} {t u : Rat}
    (a : event steps name xs t) (b : event steps name ys u)
    (check : (positions steps name).length ≤ 1) : t = u := by
  obtain ⟨i,hi,rfl⟩ := position_of_occurs a
  obtain ⟨j,hj,rfl⟩ := position_of_occurs b
  change i ∈ positions steps name at hi
  change j ∈ positions steps name at hj
  generalize positions steps name = ps at hi hj check
  rcases ps with _ | ⟨p,_ | ⟨q,qs⟩⟩
  · contradiction
  · rw [List.mem_singleton.mp hi,List.mem_singleton.mp hj]
  · simp at check

theorem twoRows {steps : Steps} {name : String} {x : Q} {xs ys : List Q} {t u : Rat}
    (a : event steps name (x::xs) t) (b : event steps name (x::ys) u)
    (i j : Nat) (p q : Message)
    (check : observations steps name List.head? = [(i,some (cls p)),(j,some (cls q))])
    (diff : cls p ≠ cls q) : t = u := by
  apply times_matching List.head? List.head? Eq _ a b rfl
  change ∀ x ∈ observations steps name List.head?, ∀ y ∈ observations steps name List.head?, _
  rw [check]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro _ (rfl|rfl) _ (rfl|rfl) same <;> first | rfl | exact (diff (Option.some.inj same)).elim |
    exact (diff (Option.some.inj same.symm)).elim

theorem update : Models sourceTheory.sig (actionsTrace witness) spdm_pk_auth.updateKey.deep := by
  intro θ _ tid _ sid _ x _ y _ t u ⟨a,b,lt⟩
  have eq : t = u := twoRows a b 89 93 m230.term m229.term rfl
    (distinctFreeMessages _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel))
  exact False.elim (Rat.lt_irrefl (show t < t from by have h : t < u := lt; rw [← eq] at h; exact h))

theorem admissible : sourceTheory.IsAdmissibleTrace (actionsTrace witness) := by
  refine ⟨valid, ?_⟩
  intro r hr
  change r ∈ [OneSharedPK.deep,OneCertificate.deep,SingleRootCert.deep,resetGetVersionInit.deep,
    updateKey.deep,rep_endSession.deep,init_endSession.deep,equality.deep] at hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · intro θ _ i _ j _ t u ⟨a,b⟩
    exact once a b (by decide +kernel)
  · intro θ _ i _ t u ⟨a,b⟩
    exact once a b (by decide +kernel)
  · intro θ _ t u ⟨a,b⟩
    exact once a b (by decide +kernel)
  · intro θ _ i _ j _ x _ y _ t u ⟨a,b,lt⟩
    have eq : t = u := once a b (by decide +kernel)
    exact False.elim (Rat.lt_irrefl (show t < t from by have h : t < u := lt; rw [← eq] at h; exact h))
  · exact update
  · intro θ _ x _ y _ i _ j _ t h
    exact False.elim (absent (by rfl) h)
  · intro θ _ x _ y _ i _ j _ t h
    exact False.elim (absent (by rfl) h)
  · exact eqLaw

end spdm_pk_auth.Exchange
