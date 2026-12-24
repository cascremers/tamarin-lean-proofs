import Distribution.examples.idbased.BP_PRECISE_IBE_toyExample.IbeChallengeHistory

namespace PreciseIBE
open Tamarin.Semantics
open BP_IBS_4.Signature.Exponent (View Coordinate zero shift pairing)
open Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

structure Keys (h : History) (q : C) : Prop where
  first : Public (observed Bob h.first q)
  second : h.both = true → Public (observed Alice h.second q)

abbrev Visible (h : History) (q : C) := Keys h q ∧ h.masks.bits q = Exposure.clear

theorem Keys.app {h} (f : FunctionSymbolName) (xs : List M) (pre : ∀ x ∈ xs, Keys h (Q x)) :
    Keys h (Q (.app f xs)) := ⟨publicApplication _ _ _ _ (fun x mem => (pre x mem).first),
      fun both => publicApplication _ _ _ _ (fun x mem => (pre x mem).second both)⟩

theorem visibleApp {h} (f : FunctionSymbolName) (xs : List M) (pre : ∀ x ∈ xs, Visible h (Q x)) :
    Visible h (Q (.app f xs)) := by
  refine ⟨Keys.app f xs (fun x mem => (pre x mem).1), h.masks.publicApp f xs ?_⟩
  intro x mem
  obtain ⟨keys,bits⟩ := pre x mem
  refine ⟨bits, publicUnmarked keys.first, ?_⟩
  change (h.both && marked Alice h.second _) = false
  cases on : h.both with
  | false => rfl
  | true => exact publicUnmarked (keys.second on)

theorem publicValue (h : History) (v : PV) : Visible h (Q (.pub v)) :=
  ⟨⟨pubPublic _,fun _ => pubPublic _⟩,rfl⟩

theorem Keys.pair {h x y} (a : Keys h (Q x)) (b : Keys h (Q y)) : Keys h (Q (tuple x y)) :=
  ⟨branchPublic a.first b.first,fun on => branchPublic (a.second on) (b.second on)⟩

theorem Keys.parts {h x y} (k : Keys h (Q (tuple x y))) : Keys h (Q x) ∧ Keys h (Q y) :=
  ⟨⟨fun p => k.first (false::p),fun on p => k.second on (false::p)⟩,
   ⟨fun p => k.first (true::p),fun on p => k.second on (true::p)⟩⟩

theorem visiblePair {h x y} (a : Visible h (Q x)) (b : Visible h (Q y)) : Visible h (Q (tuple x y)) := by
  refine ⟨a.1.pair b.1,?_⟩
  change Exposure.branch (h.masks.bits (Q x)) (h.masks.bits (Q y)) = _
  rw [a.2,b.2,Exposure.branch_clear]

theorem visibleParts {h x y} (v : Visible h (Q (tuple x y))) : Visible h (Q x) ∧ Visible h (Q y) :=
  ⟨⟨v.1.parts.1,(Exposure.branch_fields v.2).1⟩,⟨v.1.parts.2,(Exposure.branch_fields v.2).2⟩⟩

theorem Keys.mask {h x y} (a : Keys h (Q x)) (b : Keys h (Q y)) : Keys h (Q (mask x y)) := by
  apply Keys.app; intro v hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact a
  · obtain rfl := List.mem_singleton.mp hv; exact b

theorem hashKeys (h : History) (x : M) : Keys h (Q (h2 x)) := ⟨zeroPublic,fun _ => zeroPublic⟩

abbrev left (x : M) : M := .app "fst" [x]
abbrev right (x : M) : M := .app "snd" [x]
theorem Keys.right {h x} (ok : Keys h (Q x)) : Keys h (Q (right x)) :=
  ⟨fun p => ok.first (true::p), fun on p => ok.second on (true::p)⟩

theorem shareView (t : C) (sel : FV → Bool) (x : M) : observed t sel (Q (share x)) = base (16+weight t sel x) :=
  shiftBase 16 _
theorem Keys.share {h i σ r} (fire : Fire h.ex i r σ) (s : String) : Keys h (Q (share (F σ s))) := by
  obtain ⟨n,value⟩ := fire.sorted ⟨s,.fresh⟩
  change F σ s = .fresh n at value
  rw [value]
  have ok (t : C) (sel : FV → Bool) : Public (observed t sel (Q (PreciseIBE.share (.fresh n)))) := by
    rw [shareView]; apply basePublic
    change Allowed (16 + if sel n then 1 else 0)
    cases sel n <;> unfold Allowed <;> decide
  exact ⟨ok _ _,fun _ => ok _ _⟩

theorem freshKeys {h i σ r} (fire : Fire h.ex i r σ) (s : String)
    (a : weight Bob h.first (F σ s) = 0) (b : weight Alice h.second (F σ s) = 0) : Keys h (Q (F σ s)) := by
  obtain ⟨n,value⟩ := fire.sorted ⟨s,.fresh⟩
  change F σ s = .fresh n at value
  rw [value] at a b ⊢
  exact ⟨fun _ => ⟨a,fun _ _ => rfl⟩,fun _ _ => ⟨b,fun _ _ => rfl⟩⟩

theorem privateUnused {t sel id} (ne : Q id ≠ t) (s : M) : Public (observed t sel (Q (pm s (h1 id)))) := by
  change Public (shift _ (observed t sel (Q (h1 id))))
  rw [hashView,ite_eq_right ne,shiftEmpty]; exact zeroPublic

abbrev sessionPad (id master ephemeral : M) := power (em (h1 id) master) ephemeral
theorem padDegree (t : C) (sel : FV → Bool) (id mp eph : M) (master : observed t sel (Q mp) = base 17)
    (same : Q id = t) :
    observed t sel (Q (sessionPad id mp eph)) = base (27+weight t sel eph) := by
  change shift (weight t sel eph) (pairing (observed t sel (Q (h1 id))) (observed t sel (Q mp))) = _
  rw [hashView,ite_eq_left same,master,pairingBase,shiftBase]; rfl

theorem padAbsent (t : C) (sel : FV → Bool) (id mp eph : M) (different : Q id ≠ t) :
    marked t sel (Q (sessionPad id mp eph)) = false := by
  change (shift (weight t sel eph) (pairing (observed t sel (Q (h1 id))) (observed t sel (Q mp))) []).point 28 = false
  rw [hashView,ite_eq_right different,pairingEmpty,shiftEmpty]; rfl
end
end PreciseIBE
