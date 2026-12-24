/-
  The review of 1 December 2026, finding 2b (`Tests/Regression/VerdictComparisons/ObservationalEquivalence/DiffOrder.spthy`, diff mode): Tamarin
  reports an attack on diff-equivalence (found trace, 7 steps), but the two sides *are*
  observationally equivalent; Lean proves it (fixed by D292).

  The bi-rule `[ ] --> [ Out(diff('A', 'B')), Out(diff('B', 'A')) ]` has the left projection
  `[ ] --> [ Out('A'), Out('B') ]` and the right projection `[ ] --> [ Out('B'), Out('A') ]`: the
  same multiset rewriting rule, whose conclusions are a multiset. Before D292 the environment's
  `out n` named the network messages in the order a step writes them, so Lean refuted the
  equivalence (`DiffOrder.evidence.lean, historical review file`). Now a step's outputs wait on the network
  and the environment receives one of them with `recv`, chosen by the side (BDS15's `OUT`), so
  it does not see that order. Tamarin's diff-equivalence requires the *mirror* of each
  dependency graph (the same instance of the bi-rule), which outputs `'B'` where the left
  outputs `'A'`, hence its "attack".

  The proof: lockstep equivalence (notion (c)), every step matched by the same step. The two
  traces have the same entries except that each `Emit` step's two outputs are swapped. A map
  `π` of network positions (an involution that swaps the two outputs of each `Emit` step)
  relates them: the right's message at `π i` is the left's at `i`, the right's view takes
  position `π i` where the left's takes `i`, so the two views are the same list of messages;
  `recv i` on the left is matched by `recv (π i)` on the right.
-/
import Regression.VerdictComparisons.ObservationalEquivalence.DiffOrder
import TamarinDyLean.Diff.Kit

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open DY Tamarin Tamarin.Diff

namespace DiffOrder

#tamarin_disjointness

abbrev Ent := Entry Fact Action

/-! ### The rule `Emit` -/

theorem outs_left (σ : left.Emit.Vars) (v : Vector Bytes left.Emit.nFresh) :
    left.Emit.outs σ v = [pub "A", pub "B"] := by simp [left.Emit]

theorem outs_right (σ : right.Emit.Vars) (v : Vector Bytes right.Emit.nFresh) :
    right.Emit.outs σ v = [pub "B", pub "A"] := rfl

theorem checks_left {σ : left.Emit.Vars} {hs : List Nat} {es : List Ent} :
    left.Emit.checksAt σ hs es ↔ hs = [] := by
  unfold Rule.checksAt; simp [left.Emit, checkOK]

theorem checks_right {σ : right.Emit.Vars} {hs : List Nat} {es : List Ent} :
    right.Emit.checksAt σ hs es ↔ hs = [] := by
  unfold Rule.checksAt; simp [right.Emit, checkOK]

theorem okAt_length_left (σ : left.Emit.Vars) (b : Nat) : (left.Emit.okAt σ [] b).length = 3 := by
  simp [Rule.okAt, okEntries, left.Emit]

theorem okAt_length_right (σ : right.Emit.Vars) (b : Nat) : (right.Emit.okAt σ [] b).length = 3 := by
  simp [Rule.okAt, okEntries, right.Emit]

theorem frame_emit_left (es : List Ent) (σ : left.Emit.Vars) (b : Nat) :
    frameE (es ++ left.Emit.okAt σ [] b) = frameE es ++ [pub "A", pub "B"] := by
  rw [frameE_append]; erw [frameE_okAt]; rw [outs_left]

theorem frame_emit_right (es : List Ent) (σ : right.Emit.Vars) (b : Nat) :
    frameE (es ++ right.Emit.okAt σ [] b) = frameE es ++ [pub "B", pub "A"] := by
  rw [frameE_append]; erw [frameE_okAt]; rw [outs_right]

theorem frame_fresh (es : List Ent) (s : Nat) (v : Bytes) :
    frameE (es ++ [.rnd s, .net v]) = frameE es ++ [v] := by
  rw [frameE_append]; rfl

theorem frame_send (es : List Ent) (m : Bytes) :
    frameE (es ++ [.ev (isendInst m), .st (.In m)]) = frameE es := by
  rw [frameE_append]; exact List.append_nil _

/-! ### No event consumes linear facts -/

/-- No event of the entries consumes linear facts (then they are `LinearE`). -/
def NoLin (es : List Ent) : Prop :=
  ∀ (j : Nat) (ri : RuleInstance Action), es[j]? = some (.ev ri) → ri.linear = []

theorem NoLin.append {es new : List Ent} (h : NoLin es) (h' : NoLin new) : NoLin (es ++ new) := by
  intro j ri hj
  by_cases hlt : j < es.length
  · rw [List.getElem?_append_left hlt] at hj; exact h j ri hj
  · rw [List.getElem?_append_right (by omega)] at hj; exact h' _ ri hj

theorem NoLin.nil : NoLin [] := fun _ _ h => by simp at h

theorem nolin_fresh (s : Nat) (v : Bytes) : NoLin [.rnd s, .net v] := by
  intro j ri hj; rcases j with _ | _ | j <;> simp at hj

theorem nolin_send (m : Bytes) : NoLin [.ev (isendInst m), .st (.In m)] := by
  intro j ri hj
  rcases j with _ | _ | j <;> simp at hj
  subst hj; rfl

theorem nolin_okAt (r : Rule Fact Action) (σ : r.Vars) (b : Nat) : NoLin (r.okAt σ [] b) := by
  intro j ri hj
  rw [okAt_events hj]
  simp [Rule.instAt, mkInstance]

/-! ### Swapping network positions -/

/-- How the right side's view refers to the network: the left's position `i` is the right's
    `π i`. -/
def mapSeen (π : Nat → Nat) : Seen → Seen
  | .net i => .net (π i)
  | .elem m => .elem m

/-- `π` relates the two networks: an involution, the identity beyond them, with the right's
    message at `π i` the left's at `i`. -/
structure Good (π : Nat → Nat) (frL frR : List Bytes) : Prop where
  get : ∀ i, frR[π i]? = frL[i]?
  invol : ∀ i, π (π i) = i
  id : ∀ i, frL.length ≤ i → π i = i
  len : frL.length = frR.length

theorem Good.lt {π : Nat → Nat} {frL frR : List Bytes} (h : Good π frL frR) {i : Nat}
    (hi : i < frL.length) : π i < frR.length := by
  have := h.get i
  rw [List.getElem?_eq_getElem hi] at this
  obtain ⟨h', _⟩ := List.getElem?_eq_some_iff.1 this
  exact h'

theorem Good.lt' {π : Nat → Nat} {frL frR : List Bytes} (h : Good π frL frR) {j : Nat}
    (hj : j < frR.length) : π j < frL.length := by
  have := h.get (π j)
  rw [h.invol, List.getElem?_eq_getElem hj] at this
  obtain ⟨h', _⟩ := List.getElem?_eq_some_iff.1 this.symm
  exact h'

theorem Good.nil : Good (fun i => i) [] [] := ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, rfl⟩

/-- A message joins both networks at the same position (a random value of the environment). -/
theorem Good.append_same {π : Nat → Nat} {frL frR : List Bytes} (h : Good π frL frR) (v : Bytes) :
    Good π (frL ++ [v]) (frR ++ [v]) where
  get i := by
    by_cases hi : i < frL.length
    · rw [List.getElem?_append_left (h.lt hi), List.getElem?_append_left hi, h.get]
    · rw [h.id i (by omega), List.getElem?_append_right (by rw [← h.len]; omega),
        List.getElem?_append_right (by omega), h.len]
  invol := h.invol
  id i hi := h.id i (by simp at hi; omega)
  len := by simp [h.len]

/-- `π`, with the positions `n` and `n + 1` swapped. -/
def swapAt (n : Nat) (π : Nat → Nat) (i : Nat) : Nat :=
  if i = n then n + 1 else if i = n + 1 then n else π i

/-- An `Emit` step: the left's outputs `a, b` are the right's `b, a`. -/
theorem Good.append_swap {π : Nat → Nat} {frL frR : List Bytes} (h : Good π frL frR) (a b : Bytes) :
    Good (swapAt frL.length π) (frL ++ [a, b]) (frR ++ [b, a]) where
  get i := by
    have hl := h.len
    unfold swapAt
    by_cases h1 : i = frL.length
    · subst h1
      rw [if_pos rfl, List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
      rw [← hl]; simp
    · rw [if_neg h1]
      by_cases h2 : i = frL.length + 1
      · subst h2
        rw [if_pos rfl, List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
        rw [← hl]; simp
      · rw [if_neg h2]
        by_cases hi : i < frL.length
        · rw [List.getElem?_append_left (h.lt hi), List.getElem?_append_left hi, h.get]
        · rw [h.id i (by omega), List.getElem?_append_right (by omega),
            List.getElem?_append_right (by omega), List.getElem?_eq_none (by simp; omega),
            List.getElem?_eq_none (by simp; omega)]
  invol i := by
    unfold swapAt
    by_cases h1 : i = frL.length
    · simp [h1]
    · by_cases h2 : i = frL.length + 1
      · simp [h2]
      · rw [if_neg h1, if_neg h2]
        by_cases hi : i < frL.length
        · have := h.lt hi
          rw [if_neg (by rw [← h.len] at this; omega), if_neg (by rw [← h.len] at this; omega), h.invol]
        · rw [h.id i (by omega), if_neg h1, if_neg h2, h.id i (by omega)]
  id i hi := by
    simp at hi
    unfold swapAt
    rw [if_neg (by omega), if_neg (by omega), h.id i (by omega)]
  len := by simp [h.len]

/-- With `π` relating the networks, the right's view is the left's. -/
theorem view_eq {π : Nat → Nat} {frL frR : List Bytes} (hπ : ∀ i, frR[π i]? = frL[i]?) :
    ∀ vs : List Seen, viewOf frR (vs.map (mapSeen π)) = viewOf frL vs
  | [] => rfl
  | x :: vs => by
    have ih := view_eq hπ vs
    simp only [viewOf, List.map_cons, List.filterMap_cons] at ih ⊢
    cases x with
    | net i => simp only [mapSeen, Seen.value, hπ]; rw [ih]
    | elem m => simp only [mapSeen, Seen.value]; rw [ih]

/-! ### The relation between the two sides -/

structure Rel (esL : List Ent) (vsL : List Seen) (esR : List Ent) (vsR : List Seen) : Prop where
  len : esL.length = esR.length
  nolinL : NoLin esL
  nolinR : NoLin esR
  netOnly : NetOnly vsL
  valid : ∀ i, Seen.net i ∈ vsL → i < (frameE esL).length
  perm : ∃ π, Good π (frameE esL) (frameE esR) ∧ vsR = vsL.map (mapSeen π)

theorem Rel.nil : Rel [] [] [] [] where
  len := rfl
  nolinL := NoLin.nil
  nolinR := NoLin.nil
  netOnly := NetOnly.nil
  valid _ h := absurd h List.not_mem_nil
  perm := ⟨fun i => i, Good.nil, rfl⟩

theorem Rel.view {esL esR : List Ent} {vsL vsR : List Seen} (h : Rel esL vsL esR vsR) :
    viewE esR vsR = viewE esL vsL := by
  obtain ⟨π, hG, rfl⟩ := h.perm
  exact view_eq hG.get vsL

theorem Rel.flen {esL esR : List Ent} {vsL vsR : List Seen} (h : Rel esL vsL esR vsR) :
    (frameE esL).length = (frameE esR).length := by
  obtain ⟨π, hG, -⟩ := h.perm
  exact hG.len

theorem Rel.fresh {esL esR : List Ent} {vsL vsR : List Seen} (h : Rel esL vsL esR vsR) (s : Nat) :
    Rel (esL ++ [.rnd s, .net (freshValue esL.length s)]) (vsL ++ [.net (frameE esL).length])
      (esR ++ [.rnd s, .net (freshValue esR.length s)]) (vsR ++ [.net (frameE esR).length]) := by
  obtain ⟨π, hG, hvs⟩ := h.perm
  rw [← h.len, ← hG.len]
  refine ⟨by simp [h.len], h.nolinL.append (nolin_fresh _ _), h.nolinR.append (nolin_fresh _ _),
    h.netOnly.append_net _, ?_, π, ?_, ?_⟩
  · intro i hi
    rw [frame_fresh, List.length_append, List.length_singleton]
    rcases List.mem_append.1 hi with hi | hi
    · have := h.valid i hi; omega
    · simp at hi; omega
  · rw [frame_fresh, frame_fresh]; exact hG.append_same _
  · rw [hvs, List.map_append]; simp [mapSeen, hG.id _ (Nat.le_refl _)]

theorem Rel.send {esL esR : List Ent} {vsL vsR : List Seen} (h : Rel esL vsL esR vsR) (m : Bytes) :
    Rel (esL ++ [.ev (isendInst m), .st (.In m)]) vsL (esR ++ [.ev (isendInst m), .st (.In m)]) vsR := by
  refine ⟨by simp [h.len], h.nolinL.append (nolin_send _), h.nolinR.append (nolin_send _), h.netOnly,
    ?_, ?_⟩
  · intro i hi; rw [frame_send]; exact h.valid i hi
  · rw [frame_send, frame_send]; exact h.perm

theorem Rel.emit {esL esR : List Ent} {vsL vsR : List Seen} (h : Rel esL vsL esR vsR)
    (σL : left.Emit.Vars) (σR : right.Emit.Vars) :
    Rel (esL ++ left.Emit.okAt σL [] esL.length) vsL (esR ++ right.Emit.okAt σR [] esR.length) vsR := by
  obtain ⟨π, hG, hvs⟩ := h.perm
  refine ⟨by simp [h.len, okAt_length_left, okAt_length_right], h.nolinL.append (nolin_okAt _ _ _),
    h.nolinR.append (nolin_okAt _ _ _), h.netOnly, ?_, swapAt (frameE esL).length π, ?_, ?_⟩
  · intro i hi; rw [frame_emit_left, List.length_append]; have := h.valid i hi; omega
  · rw [frame_emit_left, frame_emit_right]; exact hG.append_swap _ _
  · rw [hvs]
    apply List.map_congr_left
    intro x hx
    obtain ⟨i, rfl⟩ := h.netOnly x hx
    have := h.valid i hx
    simp only [mapSeen, swapAt]
    rw [if_neg (by omega), if_neg (by omega)]

theorem Rel.recv {esL esR : List Ent} {vsL vsR : List Seen} {π : Nat → Nat} (h : Rel esL vsL esR vsR)
    (hG : Good π (frameE esL) (frameE esR)) (hvs : vsR = vsL.map (mapSeen π)) {i : Nat}
    (hi : i < (frameE esL).length) :
    Rel esL (vsL ++ [.net i]) esR (vsR ++ [.net (π i)]) := by
  refine ⟨h.len, h.nolinL, h.nolinR, h.netOnly.append_net _, ?_, π, hG, ?_⟩
  · intro k hk
    rcases List.mem_append.1 hk with hk | hk
    · exact h.valid k hk
    · simp at hk; omega
  · rw [hvs, List.map_append]; rfl

/-- The right's index of a message the left has not received is not in the right's view. -/
theorem not_mem_right {esL esR : List Ent} {vsL vsR : List Seen} {π : Nat → Nat} (h : Rel esL vsL esR vsR)
    (hG : Good π (frameE esL) (frameE esR)) (hvs : vsR = vsL.map (mapSeen π)) {i : Nat}
    (hn : Seen.net i ∉ vsL) : Seen.net (π i) ∉ vsR := by
  rw [hvs]
  intro hmem
  obtain ⟨x, hx, hxe⟩ := List.mem_map.1 hmem
  obtain ⟨k, rfl⟩ := h.netOnly x hx
  simp only [mapSeen, Seen.net.injEq] at hxe
  have : k = i := by rw [← hG.invol k, hxe, hG.invol]
  subst this
  exact hn hx

theorem not_mem_left {esL esR : List Ent} {vsL vsR : List Seen} {π : Nat → Nat}
    (hG : Good π (frameE esL) (frameE esR)) (hvs : vsR = vsL.map (mapSeen π)) {j : Nat}
    (hn : Seen.net j ∉ vsR) : Seen.net (π j) ∉ vsL := by
  intro hmem
  apply hn
  rw [hvs]
  exact List.mem_map.2 ⟨_, hmem, by simp [mapSeen, hG.invol]⟩

/-! ### Lockstep equivalence, hence observational equivalence -/

/-- **Lockstep equivalence** (notion (c)): each step is matched by the same step; `recv i` by
    `recv (π i)`. -/
theorem lockstep :
    Tamarin.Diff.LockstepEquivalence sig left.rules left.Restrictions right.rules right.Restrictions := by
  refine lockstep_of_entries trace_disjoint Rel Rel.nil ?_ ?_
  · intro esL vsL esR vsR h l esL' vsL' hL
    cases hL with
    | fresh s _ _ =>
      have hI := h.fresh s
      exact ⟨_, _, .fresh esR vsR s (linearE_of_nolin hI.nolinR) trivial, hI⟩
    | send ρ m hm _ _ =>
      have hI := h.send m
      exact ⟨_, _, .send esR vsR ρ m (by rw [h.view]; exact hm) (linearE_of_nolin hI.nolinR) trivial, hI⟩
    | test ρ₁ ρ₂ h1 h2 _ _ =>
      exact ⟨esR, vsR, .test esR vsR ρ₁ ρ₂ (by rw [h.view]; exact h1) (by rw [h.view]; exact h2)
        (linearE_of_nolin h.nolinR) trivial, h⟩
    | recv i hi hn =>
      obtain ⟨π, hG, hvs⟩ := h.perm
      exact ⟨esR, _, .recv esR vsR (π i) (hG.lt hi) (not_mem_right h hG hvs hn), h.recv hG hvs hi⟩
    | elem ρ x m hx hm => exact absurd hm (not_mem_elems rfl)
    | rule j σ hs hwf hc _ _ =>
      obtain ⟨jv, hj⟩ := j
      match jv, hj, σ, hc with
      | 0, hj, σ, hc =>
        change left.Emit.checksAt σ hs esL at hc
        obtain rfl := checks_left.1 hc
        have hI := h.emit σ ⟨⟩
        exact ⟨_, _, StepE.rule (rules := right.rules) esR vsR ⟨0, by decide⟩ (⟨⟩ : right.Emit.Vars) []
          trivial (checks_right.2 rfl) (linearE_of_nolin hI.nolinR) trivial, hI⟩
      | n + 1, hj, _, _ => exact absurd hj (by simp [left.rules])
  · intro esL vsL esR vsR h l esR' vsR' hR
    cases hR with
    | fresh s _ _ =>
      have hI := h.fresh s
      exact ⟨_, _, .fresh esL vsL s (linearE_of_nolin hI.nolinL) trivial, hI⟩
    | send ρ m hm _ _ =>
      have hI := h.send m
      exact ⟨_, _, .send esL vsL ρ m (by rw [← h.view]; exact hm) (linearE_of_nolin hI.nolinL) trivial, hI⟩
    | test ρ₁ ρ₂ h1 h2 _ _ =>
      exact ⟨esL, vsL, .test esL vsL ρ₁ ρ₂ (by rw [← h.view]; exact h1) (by rw [← h.view]; exact h2)
        (linearE_of_nolin h.nolinL) trivial, h⟩
    | recv j hj hn =>
      obtain ⟨π, hG, hvs⟩ := h.perm
      have hI := h.recv hG hvs (hG.lt' hj)
      rw [hG.invol] at hI
      exact ⟨esL, _, .recv esL vsL (π j) (hG.lt' hj) (not_mem_left hG hvs hn), hI⟩
    | elem ρ x m hx hm => exact absurd hm (not_mem_elems rfl)
    | rule j σ hs hwf hc _ _ =>
      obtain ⟨jv, hj⟩ := j
      match jv, hj, σ, hc with
      | 0, hj, σ, hc =>
        change right.Emit.checksAt σ hs esR at hc
        obtain rfl := checks_right.1 hc
        have hI := h.emit ⟨⟩ σ
        exact ⟨_, _, StepE.rule (rules := left.rules) esL vsL ⟨0, by decide⟩ (⟨⟩ : left.Emit.Vars) []
          trivial (checks_left.2 rfl) (linearE_of_nolin hI.nolinL) trivial, hI⟩
      | n + 1, hj, _, _ => exact absurd hj (by simp [right.rules])

/-- **Observational equivalence of `DiffOrder`**, although Tamarin reports an attack on
    diff-equivalence: the environment does not see the order of a step's outputs (D292). -/
theorem Observational_equivalence_proof : Observational_equivalence :=
  lockstep.observational

end DiffOrder
