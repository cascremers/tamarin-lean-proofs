import Distribution.examples.experiments.DJB.DjbOrigins

namespace DJB.Protection
open Tamarin.Semantics DHObservation ConstructorOccurrence
open Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def select (a b : C) (n : FV) := decide (Q (.fresh n) = a ∨ Q (.fresh n) = b)
variable {ex : Exe} {σ τ : GS} {i j : Nat}
theorem selector (a b : C) {r} (f : Fire ex i r σ) (v : String) :
    view (select a b) (Q (F σ v)) = atom (decide (Q (F σ v) = a ∨ Q (F σ v) = b)) := by
  obtain ⟨n,h⟩ := f.sorted ⟨v,.fresh⟩
  unfold F; rw [h]; rfl

theorem excluded {a b : C} {r} (f : Fire ex i r σ) {v : String} (ha : Q (F σ v) ≠ a) (hb : Q (F σ v) ≠ b) :
    view (select a b) (Q (F σ v)) = atom false := by rw [selector _ _ f]; simp [ha,hb]

theorem safeFresh {a b : C} {r} {allow} (f : Fire ex i r σ) {v : String} (ha : Q (F σ v) ≠ a) (hb : Q (F σ v) ≠ b) :
    (Policy.mk (select a b) allow).Safe (Q (F σ v)) := by
  refine ⟨?_,?_⟩
  · change Public (view (select a b) _)
    rw [excluded f ha hb]; exact atomPublic
  · obtain ⟨n,h⟩ := f.sorted ⟨v,.fresh⟩
    unfold F; rw [h]; rfl

theorem secret {r s} (f : Fire ex i r σ) (g : Fire ex j s τ) (u v : String) (x : M) (eq : Q (share (F τ v)) = Q x) :
    ¬ Public (view (select (Q (F σ u)) (Q (F τ v))) (Q (hash (pow x (F σ u))))) := by
  let sel := select (Q (F σ u)) (Q (F τ v))
  change ¬ Public (power (view sel (Q x)) (view sel (Q (F σ u))))
  rw [← eq]
  change ¬ Public (power (power publicName (view sel (Q (F τ v)))) (view sel (Q (F σ u))))
  unfold sel
  rw [selector _ _ f,selector _ _ g]
  simp only [or_true,true_or,decide_true]
  intro bad
  exact Bool.noConfusion (show true = false from (bad []).2)

theorem parts {a b x y : M} (eq : Q (tup a b) = Q (tup x y)) : Q a = Q x ∧ Q b = Q y := by
  have left := congrArg (fun q : C => MsgE.applySym "fst" [q]) eq
  have right := congrArg (fun q : C => MsgE.applySym "snd" [q]) eq
  rw [TupleTags.left_pair (by exact .head _),TupleTags.left_pair (by exact .head _)] at left
  rw [TupleTags.right_pair (by exact .tail _ (.head _)),TupleTags.right_pair (by exact .tail _ (.head _))] at right
  exact ⟨left,right⟩

theorem encParts {a b x y : M} (eq : Q (enc a b) = Q (enc x y)) : Q a = Q x ∧ Q b = Q y := by
  have h := application_fields cipher [a,b] [x,y] (fieldsOK _) eq
  exact ⟨(List.cons.inj h).1,(List.cons.inj (List.cons.inj h).2).1⟩

theorem notPair {a b : M} {x : M} (h : Q (tup a b) = Q (lit "0") ∨ Q (tup a b) = Q (share x)) : False := by
  rcases h with h | h
  · exact Bool.noConfusion (show false = true from congrArg (fun q => (view (fun _ => false) q []).2 2) h)
  · let w := (view (fun _ => false) (Q x) []).1
    have z : ∀ w : Fin 3, ∃ d : Fin 3, false ≠ decide (d+w = 2) := by decide
    obtain ⟨d,hd⟩ := z w
    exact hd (congrArg (fun q => (view (fun _ => false) q []).2 d) h)

theorem freshNotEnc {r} (f : Fire ex i r σ) {x y : M} (v : String) : Q (enc x y) ≠ Q (F σ v) := by
  obtain ⟨n,eq⟩ := f.sorted ⟨v,.fresh⟩
  unfold F; rw [eq]
  intro h
  let p := (ConstructorOccurrence.model cipher (fun _ => true)).onClass (fieldsOK _)
  exact Bool.noConfusion (show true = false from congrArg (fun q => (p q).2 [false]) h)

theorem shareInj {r s} (f : Fire ex i r σ) (g : Fire ex j s τ) {u v : String}
    (eq : Q (share (F σ u)) = Q (share (F τ v))) : Q (F σ u) = Q (F τ v) := by
  apply Classical.byContradiction; intro ne
  let sel := select (Q (F τ v)) (Q (F τ v))
  have h : power publicName (view sel (Q (F σ u))) = power publicName (view sel (Q (F τ v))) := congrArg (view sel) eq
  unfold sel at h
  rw [excluded f ne ne,selector _ _ g] at h
  simp only [or_true,decide_true] at h
  exact Bool.noConfusion (show false = true from congrArg (fun q => (q []).2 1) h)

theorem staticInj {r s} (f : Fire ex i r σ) (g : Fire ex j s τ) {u v : String}
    {x : M} (eq : Q (hash (pow x (F σ u))) = Q (hash (pow x (F τ v))))
    (shareX : ∃ t, x = share t) : Q (F σ u) = Q (F τ v) := by
  obtain ⟨t,rfl⟩ := shareX
  apply Classical.byContradiction; intro ne
  let sel := select (Q (F τ v)) (Q (F τ v))
  have h : power (view sel (Q (share t))) (view sel (Q (F σ u))) =
      power (view sel (Q (share t))) (view sel (Q (F τ v))) := congrArg (view sel) eq
  unfold sel at h
  rw [excluded f ne ne,selector _ _ g] at h
  simp only [or_true,decide_true] at h
  let w := (view sel (Q t) []).1
  have z : ∀ w : Fin 3, ∃ d : Fin 3, decide (d+0+w = 2) ≠ decide (d+1+w = 2) := by decide
  obtain ⟨d,hd⟩ := z w
  exact hd (congrArg (fun q => (q []).2 d) h)

end
end DJB.Protection
