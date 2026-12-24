import Distribution.examples.features.auto_sources.tamarin_repo.sapic.statVerifLeftRight.Shared.StatDeviceRead

namespace StatVerif_Security_Device.Device
open Tamarin.Semantics CausalPredecessor
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

open Target
variable {ex : X} {i j : Nat} {σ τ : S} {k x y s : C} (valid : Valid ex) (adm : Admits ex)
variable {d : Target}

/-- The indicated side was never selected in this cell. -/
structure Protected (ex : X) (d : Target) (s : C) : Prop where
  cell : Cell ex s (cls (.fresh d.key))
  issued : Issued ex d.hidden (cls (.fresh d.payload)) (cls (.fresh d.key))
  quiet : ∀ t, ¬ Ins ex s (cls (side d.hidden)) t

include valid in
theorem Protected.component (p : Protected ex d s) {b : Bool} (h : Issued ex b x k) :
    (b = d.hidden ∧ k = cls (.fresh d.key)) ∨ d.Clear x := by
  obtain ⟨n,rfl,alloc⟩ := h.fresh valid
  by_cases same : n = d.payload
  · subst n
    exact Or.inl (h.same valid p.issued)
  refine Or.inr (d.clear_fresh ?_ same)
  rintro rfl
  obtain ⟨i,σ,f,eq,_⟩ := h
  obtain ⟨_,_,a⟩ := p.cell.key_allocated valid
  have used : row "Fr" [q σ (fieldName b)] ∈ ((userRule b).inst E σ).premises :=
    by cases b <;> exact .tail _ (.head _)
  rw [eq] at used
  obtain ⟨c,hc,hn⟩ := (f.allocatedWith_iff valid clean used _).mp a
  cases b <;> obtain rfl := List.mem_singleton.mp hc
  · have bad : "State_1111211" = "State_11" := hn
    contradiction
  · have bad : "State_11112111" = "State_11" := hn
    contradiction

include valid in
theorem Protected.send (p : Protected ex d s) (f : Fire ex i R[60] σ) :
    d.Clear (cls (packet (v σ "lm") (v σ "rm") (v σ "sk"))) := by
  obtain ⟨j,τ,lt,g,same⟩ := prev valid f R[60].premises[0] (.head _) R[59] R[59].conclusions[0] rfl
  apply d.send
  intro b
  have sk : q τ "sk" = q σ "sk" := Option.some.inj (congrArg (·[3]?) same)
  have field : q τ (fieldName b) = cls (Target.component b (v σ "lm") (v σ "rm")) := by
    cases b
    · exact Option.some.inj (congrArg (·[0]?) same)
    · exact Option.some.inj (congrArg (·[1]?) same)
  have h := user valid g b
  rw [sk,field] at h
  exact p.component valid h

include valid adm in
theorem Protected.read (p : Protected ex d s) (b : Bool) {r} (f : Fire ex i r σ)
    (h : Read ex i (q σ "s") (q σ "sk") (q σ "x") (q σ "y") (cls (side b)))
    (earlier : ∀ {j τ}, j < i → Fire ex j R[37] τ →
      d.Clear (cls (packet (v τ "x") (v τ "y") (v τ "sk")))) :
    d.Clear (cls (Target.component b (v σ "x") (v σ "y"))) := by
  obtain ⟨j,τ,t,lt,g,hs,hk,hx,hy,event⟩ := h
  have off : b = d.hidden → q τ "sk" ≠ cls (.fresh d.key) := by
    intro same eq
    obtain ⟨w,ins,_⟩ := lookup adm (s := v σ "s") (a := side b)
      (f.sorted ⟨"s",.msg⟩) (side_built _) event
    have cell := cell_origin valid (s := q τ "s") (k := q τ "sk")
      g R[37].premises[0] (.head _) rfl
    rw [hs,eq] at cell
    have matchCell := cell.unique valid p.cell
    change Ins ex (q σ "s") _ w at ins
    rw [matchCell,same] at ins
    exact p.quiet w ins
  have clear := d.receive b (x := v τ "x") (y := v τ "y") (k := v τ "sk") (earlier lt g) off
  cases b
  · change d.Clear (q σ "x")
    exact hx ▸ (show d.Clear (q τ "x") from clear)
  · change d.Clear (q σ "y")
    exact hy ▸ (show d.Clear (q τ "y") from clear)

abbrev D := T.protocolAndDeductionRules.drop R.length

include valid in
theorem Protected.independent (p : Protected ex d s) (f : Fire ex i D[2] σ) :
    d.Clear (cls (σ ⟨"x",.fresh⟩)) := by
  obtain ⟨n,value⟩ := f.sorted ⟨"x",.fresh⟩
  rw [value]
  have used : row "Fr" [cls (.fresh n)] ∈ (D[2].inst E σ).premises := by
    rw [← value]
    exact .head _
  apply d.clear_fresh
  · intro same
    obtain ⟨_,_,a⟩ := p.cell.key_allocated valid
    rw [same] at used
    obtain ⟨c,hc,h⟩ := (f.allocatedWith_iff valid clean used _).mp a
    obtain rfl := List.mem_singleton.mp hc
    have bad : "K" = "State_11" := h
    contradiction
  · intro same
    obtain ⟨_,_,a⟩ := p.issued.fresh valid
    rw [same] at used
    obtain ⟨c,hc,h⟩ := (f.allocatedWith_iff valid clean used _).mp a
    obtain rfl := List.mem_singleton.mp hc
    have bad : "K" = userState d.hidden := h
    unfold userState at bad
    split at bad <;> contradiction

end StatVerif_Security_Device.Device
