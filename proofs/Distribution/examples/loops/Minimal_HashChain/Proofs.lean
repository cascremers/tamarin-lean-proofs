/-
  `Loop_Start`, `Loop_Success_ord` and `Loop_charn` of
  `examples/loops/Minimal_HashChain.spthy`, without hypotheses.

  `Check0` stores a token `Loop(lid, kOrig, kOrig)` for its fresh `lid`; `Check` consumes
  `Loop(lid, k, kOrig)` and stores `Loop(lid, f(k), kOrig)`, logging `Loop(lid, k, kOrig)`; `Success`
  consumes the token. As in `Distribution/examples/loops/Minimal_Loop_Example/Proofs.lean`: `Check0` comes before every token of
  `lid`, with the same `kOrig` (induction on the token's position), and the tokens form one chain
  (`chain_order`, with `Linear`). So `Success` comes after every `Check`, and the first `Check`, the
  one that consumed `Check0`'s token, logged `Loop(lid, kOrig, kOrig)`.
-/
import Distribution.examples.loops.Minimal_HashChain.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace Minimal_HashChain

#tamarin_disjointness

section Chain

variable {es : List (Entry Fact Action)}

def tokL (es : List (Entry Fact Action)) (lid : Bytes) (t : Nat) : Prop :=
  ∃ k kOrig, es[t]? = some (.st (.user (Fact.Loop lid k kOrig)))

def cons (es : List (Entry Fact Action)) (e t : Nat) : Prop :=
  ∃ ri : RuleInstance Action, es[e]? = some (.ev ri) ∧ ri.linear[0]? = some t

/-- The `Check` step at `e` consumes the token at `t`, and logs its arguments. -/
def checkAt (es : List (Entry Fact Action)) (lid : Bytes) (e t : Nat) : Prop :=
  cons es e t ∧ t < e ∧ tokL es lid t ∧ (∃ ri : RuleInstance Action, es[e]? = some (.ev ri) ∧ ri.rule = "Check") ∧
    ∀ k kOrig, es[t]? = some (.st (.user (Fact.Loop lid k kOrig))) →
      ActionAt (build es) e (LAction.user (Action.Loop lid k kOrig))

theorem tok_origin (hes : ReachableE rules es) {t : Nat} {lid k kOrig : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.Loop lid k kOrig)))) :
    (∃ pre σ hs, StepAt rules es pre Check0 σ hs ∧ lid = freshValue (pre.length + 0) 32 ∧ σ.kOrig = kOrig ∧
      k = kOrig ∧ t = pre.length + Check0.nFresh + 1 + 0) ∨
    (∃ pre σ hs, StepAt rules es pre Check σ hs ∧ σ.loopId = lid ∧ f(σ.k) = k ∧ σ.kOrig = kOrig ∧
      t = pre.length + Check.nFresh + 1 + 0) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Gen_Start, Gen_Step, Gen_Stop, Check0, Check, Success] at hm; done)
  · simp only [Check0, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.Loop.injEq] at hf
      obtain ⟨h1, h2, h3⟩ := hf
      exact .inl ⟨pre, σ, hs, hstep, by (rw [← h1]; try dsimp only [Check0.loopId]; rw [freshVec_get _ _ 0 (by decide)]), h3, h2.symm.trans h3, rfl⟩
  · simp only [Check, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.Loop.injEq] at hf
      obtain ⟨h1, h2, h3⟩ := hf
      exact .inr ⟨pre, σ, hs, hstep, h1, h2, h3, rfl⟩

theorem check_step {pre : List (Entry Fact Action)} {σ : Check.Vars} {hs : List Nat}
    (hstep : StepAt rules es pre Check σ hs) :
    ∃ t, hs = [t] ∧ t < pre.length ∧ es[t]? = some (.st (.user (Fact.Loop σ.loopId σ.k σ.kOrig))) := by
  have hln : hs.length = 1 := by have := hstep.checks.1; simpa [Check] using this
  match hs, hln with
  | [t], _ =>
    obtain ⟨hlt, hf⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [Check]))
    simp only [Check, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hlt hf
    exact ⟨t, rfl, hlt, hf⟩

/-- The event of `Loop(lid, k, kOrig)`: a `Check` step that consumes `Loop(lid, k, kOrig)`. -/
theorem loop_cons (hes : ReachableE rules es) {j : Nat} {lid k kOrig : Bytes}
    (hj : ActionAt (build es) j (LAction.user (Action.Loop lid k kOrig))) :
    ∃ (ri : RuleInstance Action) (t : Nat), es[j]? = some (.ev ri) ∧ ri.linear[0]? = some t ∧ t < j ∧
      es[t]? = some (.st (.user (Fact.Loop lid k kOrig))) ∧ ri.rule = "Check" := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es j _).1 hj
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Gen_Start, Gen_Step, Gen_Stop, Check0, Check, Success] at hact; done)
  simp only [Check, List.mem_singleton, Action.Loop.injEq] at hact
  obtain ⟨h1, h2, h3⟩ := hact
  obtain ⟨t, rfl, hlt, ht⟩ := check_step hstep
  refine ⟨_, t, hri, by simp [Rule.instAt, mkInstance, Check, Prem.isLinear], by simp [Check]; omega, ?_,
    by simp [Rule.instAt, mkInstance, Check]⟩
  rw [h1, h2, h3]; exact ht

/-- The event of `Success(lid, kOrig)`: a `Success` step that consumes a token of `lid`. -/
theorem success_cons (hes : ReachableE rules es) {j : Nat} {lid kOrig : Bytes}
    (hj : ActionAt (build es) j (LAction.user (Action.Success lid kOrig))) :
    ∃ (ri : RuleInstance Action) (t : Nat), es[j]? = some (.ev ri) ∧ ri.linear[0]? = some t ∧ t < j ∧
      tokL es lid t ∧ ri.rule = "Success" := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es j _).1 hj
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Gen_Start, Gen_Step, Gen_Stop, Check0, Check, Success] at hact; done)
  simp only [Success, List.mem_singleton, Action.Success.injEq] at hact
  obtain ⟨h1, -⟩ := hact
  have hln : hs.length = 2 := by have := hstep.checks.1; simpa [Success] using this
  match hs, hln with
  | [t, h2], _ =>
    obtain ⟨hlt, hf⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [Success]))
    simp only [Success, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hlt hf
    refine ⟨_, t, hri, by simp [Rule.instAt, mkInstance, Success, Prem.isLinear], by simp [Success]; omega,
      ⟨σ.kZero, σ.kOrig, by rw [h1]; exact hf⟩, by simp [Rule.instAt, mkInstance, Success]⟩

/-- **`Check0` comes before every token of `lid`, with its `kOrig`.** -/
theorem token_start (hes : ReachableE rules es) {lid kOrig : Bytes} :
    ∀ t k, es[t]? = some (.st (.user (Fact.Loop lid k kOrig))) →
      ∃ pre σ hs, StepAt rules es pre Check0 σ hs ∧ lid = freshValue (pre.length + 0) 32 ∧ σ.kOrig = kOrig ∧
        pre.length + Check0.nFresh + 1 + 0 ≤ t := by
  intro t
  refine Nat.strongRecOn (motive := fun t => ∀ k, es[t]? = some (.st (.user (Fact.Loop lid k kOrig))) →
    ∃ pre σ hs, StepAt rules es pre Check0 σ hs ∧ lid = freshValue (pre.length + 0) 32 ∧ σ.kOrig = kOrig ∧
      pre.length + Check0.nFresh + 1 + 0 ≤ t) t ?_
  intro t ih k ht
  rcases tok_origin hes ht with ⟨pre, σ, hs, hstep, hx, hk, -, rfl⟩ | ⟨pre, σ, hs, hstep, h1, -, h3, rfl⟩
  · exact ⟨pre, σ, hs, hstep, hx, hk, Nat.le_refl _⟩
  · obtain ⟨t', rfl, hlt, ht'⟩ := check_step hstep
    rw [h1, h3] at ht'
    obtain ⟨p, σ', hs', hst, hx', hk', hle⟩ := ih t' (by simp [Check]; omega) _ ht'
    exact ⟨p, σ', hs', hst, hx', hk', by simp [Check]; omega⟩

/-- **The tokens of `lid` form one chain.** -/
theorem chain (hes : ReachableE rules es) (hl : LinearE es) {lid : Bytes} :
    ∀ t2 t1, tokL es lid t1 → tokL es lid t2 → t1 < t2 → ∃ e, checkAt es lid e t1 ∧ e < t2 := by
  intro t2 t1 h1 h2 hlt
  obtain ⟨k1, ko1, ht1⟩ := h1
  obtain ⟨p, σ0, hs0, hst0, hx0, -, -⟩ := token_start hes t1 k1 ht1
  refine chain_order (tok := tokL es lid) (cons := cons es) (loop := checkAt es lid)
    (t0 := p.length + Check0.nFresh + 1 + 0) (fun e t h => ⟨h.1, h.2.1, h.2.2.1⟩) ?_ ?_ ?_ t2 t1 ⟨k1, ko1, ht1⟩ h2 hlt
  · rintro t ⟨k, ko, ht⟩
    rcases tok_origin hes ht with ⟨pre, σ, hs, hstep, hx, -, -, rfl⟩ | ⟨pre, σ, hs, hstep, h1', -, h3', rfl⟩
    · obtain ⟨hp, -, -⟩ := hst0.fresh_unique rule_names_nodup hstep (by decide) (by decide) (hx0.symm.trans hx)
      exact .inl (by rw [hp])
    · obtain ⟨t', rfl, hlt', ht'⟩ := check_step hstep
      have hev := hstep.event
      refine .inr ⟨pre.length + Check.nFresh, t', ⟨⟨_, hev, by simp [Rule.instAt, mkInstance, Check, Prem.isLinear]⟩,
        by simp [Check]; omega, ⟨σ.k, σ.kOrig, by rw [← h1']; exact ht'⟩, ⟨_, hev, by simp [Rule.instAt, mkInstance,
        Check]⟩, fun k' ko' hk => ?_⟩, rfl⟩
      rw [ht'] at hk
      simp only [Option.some.injEq, Entry.st.injEq, LFact.user.injEq, Fact.Loop.injEq] at hk
      obtain ⟨-, rfl, rfl⟩ := hk
      exact (actionAt_build trace_disjoint es _ _).2 ⟨_, hev, by simp [Rule.instAt, mkInstance, Check, h1']⟩
  · rintro t ⟨k, ko, ht⟩
    obtain ⟨q, σ', hs', hst', hx', -, hle⟩ := token_start hes t k ht
    obtain ⟨hp, -, -⟩ := hst0.fresh_unique rule_names_nodup hst' (by decide) (by decide) (hx0.symm.trans hx')
    omega
  · rintro e e' t ⟨ri, hri, hli⟩ ⟨ri', hri', hli'⟩
    exact (hl e e' 0 0 t ri ri' hri hri' hli hli').1

end Chain

theorem names_ne {es : List (Entry Fact Action)} {e : Nat} {ri ri' : RuleInstance Action}
    (h : es[e]? = some (.ev ri)) (h' : es[e]? = some (.ev ri')) (hn : ri.rule ≠ ri'.rule) : False := by
  rw [h] at h'
  simp only [Option.some.injEq, Entry.ev.injEq] at h'
  exact hn (by rw [h'])

theorem Loop_Start_proof : Loop_Start := by
  intro tr h _ _ lid k kOrig i hi
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨ri, t, hri, hli, hlt, ht, -⟩ := loop_cons hes hi
  obtain ⟨p, σ, hs, hst, hx, hk, hle⟩ := token_start hes t k ht
  refine ⟨p.length + Check0.nFresh, (actionAt_build trace_disjoint es _ _).2 ⟨_, hst.event, ?_⟩, by omega⟩
  simp only [Rule.instAt, mkInstance, Check0, List.map_cons, List.map_nil, List.mem_singleton, LAction.user.injEq,
    Action.Start.injEq]
  (rw [hx]; try dsimp only [Check0.loopId]; rw [freshVec_get _ _ 0 (by decide)])
  exact ⟨rfl, hk.symm⟩

theorem Loop_Success_ord_proof : Loop_Success_ord := by
  rintro tr h hlin - lid k kOrig1 kOrig2 i j ⟨hi, hj⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨rs, t1, hrs, hls, hlt1, ht1, hns⟩ := success_cons hes hj
  obtain ⟨rc, t2, hrc, hlc, hlt2, ht2, hnc⟩ := loop_cons hes hi
  have ht2' : tokL es lid t2 := ⟨k, kOrig1, ht2⟩
  rcases Nat.lt_trichotomy t1 t2 with hlt | rfl | hlt
  · obtain ⟨e, ⟨⟨r1, hr1, hl1⟩, -, -, ⟨r2, hr2, hn2⟩, -⟩, -⟩ := chain hes hl t2 t1 ht1 ht2' hlt
    obtain rfl := (hl e j 0 0 t1 r1 rs hr1 hrs hl1 hls).1
    exact (names_ne hr2 hrs (by rw [hn2, hns]; decide)).elim
  · obtain rfl := (hl j i 0 0 t1 rs rc hrs hrc hls hlc).1
    exact (names_ne hrs hrc (by rw [hns, hnc]; decide)).elim
  · obtain ⟨e, ⟨⟨r1, hr1, hl1⟩, -, -, -, -⟩, hle⟩ := chain hes hl t1 t2 ht2' ht1 hlt
    obtain rfl := (hl e i 0 0 t2 r1 rc hr1 hrc hl1 hlc).1
    omega

theorem Loop_charn_proof : Loop_charn := by
  intro tr h hlin _ lid k kOrig i hi
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨ri, t, hri, hli, hlt, ht, -⟩ := loop_cons hes hi
  obtain ⟨p, σ, hs, hst, hx, hk, hle⟩ := token_start hes t k ht
  -- `Check0`'s token
  have h0 : es[p.length + Check0.nFresh + 1 + 0]? = some (.st (.user (Fact.Loop lid kOrig kOrig))) := by
    have := hst.conc 0 (by simp [Check0])
    simp only [Check0, List.getElem_cons_zero] at this ⊢
    (rw [this, hx, ← hk]; try dsimp only [Check0.loopId]; rw [freshVec_get _ _ 0 (by decide)])
  rcases Nat.lt_or_ge (p.length + Check0.nFresh + 1 + 0) t with hlt0 | hge
  · obtain ⟨e, ⟨-, -, -, -, hact⟩, -⟩ := chain hes hl t _ ⟨_, _, h0⟩ ⟨k, kOrig, ht⟩ hlt0
    exact ⟨e, hact _ _ h0⟩
  · have ht0 : t = p.length + Check0.nFresh + 1 + 0 := by omega
    rw [ht0, h0] at ht
    simp only [Option.some.injEq, Entry.st.injEq, LFact.user.injEq, Fact.Loop.injEq] at ht
    obtain ⟨-, rfl, -⟩ := ht
    exact ⟨i, hi⟩

/-! ### The `ChainKey` lemmas

`Gen_Start` stores `Gen(seed, seed)` for its fresh `seed`; `Gen_Step` consumes `Gen(seed, c)`, logs
`ChainKey(c)` and stores `Gen(seed, f(c))`; `Gen_Stop` consumes `Gen(seed, kZero)`, logs
`ChainKey(kZero)` and stores `!Final(kZero)`. Since `f(c)` is no fresh value and `f` is free (a node,
injective), `ChainKey(f(c))` implies `ChainKey(c)`, hence `ChainKey(fⁿ(c))` implies `ChainKey(c)`.
The keys of the tokens of `lid` are `fⁿ(kOrig)`, and those after a `Check` step with key `k` are
`fⁿ⁺¹(k)` (with the chain). -/

/-- `f` applied `n` times. -/
def fpow : Nat → Bytes → Bytes
  | 0, k => k
  | n + 1, k => f(fpow n k)

theorem app_f (c : Bytes) : f(c) = node "f" [c] := TamarinDyLean.app_of_freeSym sig (by decide) [c]

theorem f_ne_fresh (c : Bytes) (n : Nat) : f(c) ≠ freshValue n 32 := by
  intro e
  have h := isFresh_freshValue n
  rw [← e, app_f] at h
  simp [isFresh, bytes_disjoint.rnd_node] at h

theorem f_inj {a b : Bytes} (h : f(a) = f(b)) : a = b := by
  rw [app_f, app_f] at h
  simpa using (node_inj h).2

section Keys

variable {es : List (Entry Fact Action)}

/-- A logged `ChainKey(c)`: a stored `Gen(seed, c)`. -/
theorem chainkey_gen (hes : ReachableE rules es) {j : Nat} {c : Bytes}
    (hj : ActionAt (build es) j (LAction.user (Action.ChainKey c))) :
    ∃ (t : Nat) (seed : Bytes), es[t]? = some (.st (.user (Fact.Gen seed c))) := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es j _).1 hj
  obtain ⟨pre, r, σ, hs, hstep, -, -, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Gen_Start, Gen_Step, Gen_Stop, Check0, Check, Success] at hact; done)
  · simp only [Gen_Step, List.mem_singleton, Action.ChainKey.injEq] at hact
    have hln : hs.length = 1 := by have := hstep.checks.1; simpa [Gen_Step] using this
    match hs, hln with
    | [t], _ =>
      obtain ⟨-, hf⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [Gen_Step]))
      simp only [Gen_Step, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hf
      exact ⟨t, σ.seed, by rw [hact]; exact hf⟩
  · simp only [Gen_Stop, List.mem_singleton, Action.ChainKey.injEq] at hact
    have hln : hs.length = 1 := by have := hstep.checks.1; simpa [Gen_Stop] using this
    match hs, hln with
    | [t], _ =>
      obtain ⟨-, hf⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [Gen_Stop]))
      simp only [Gen_Stop, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hf
      exact ⟨t, σ.seed, by rw [hact]; exact hf⟩

/-- A stored `Gen(seed, f(c))` comes from a `Gen_Step` that logs `ChainKey(c)`. -/
theorem gen_pred (hes : ReachableE rules es) {t : Nat} {seed c : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.Gen seed f(c))))) :
    ∃ j, ActionAt (build es) j (LAction.user (Action.ChainKey c)) := by
  obtain ⟨pre, r, σ, hs, k, hk, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hk
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Gen_Start, Gen_Step, Gen_Stop, Check0, Check, Success] at hm; done)
  · simp only [Gen_Start, List.length_cons, List.length_nil] at hk hf
    match k, hk with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.Gen.injEq] at hf
      exact (f_ne_fresh c (pre.length + 0) (by (rw [← hf.2]; try dsimp only [Gen_Start.seed]; rw [freshVec_get _ _ 0 (by decide)]))).elim
  · simp only [Gen_Step, List.length_cons, List.length_nil] at hk hf
    match k, hk with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.Gen.injEq] at hf
      have hc := f_inj hf.2
      refine ⟨_, (actionAt_build trace_disjoint es _ _).2 ⟨_, hstep.event, ?_⟩⟩
      simp [Rule.instAt, mkInstance, Gen_Step, hc]

/-- **`ChainKey(fⁿ(c))` implies `ChainKey(c)`.** -/
theorem chainkey_fpow (hes : ReachableE rules es) {c : Bytes} :
    ∀ n j, ActionAt (build es) j (LAction.user (Action.ChainKey (fpow n c))) →
      ∃ j', ActionAt (build es) j' (LAction.user (Action.ChainKey c))
  | 0, j, hj => ⟨j, hj⟩
  | n + 1, j, hj => by
    obtain ⟨t, seed, ht⟩ := chainkey_gen hes hj
    obtain ⟨j', hj'⟩ := gen_pred hes ht
    exact chainkey_fpow hes n j' hj'

/-- A stored `!Final(kZero)` comes from a `Gen_Stop` that logs `ChainKey(kZero)`. -/
theorem final_chainkey (hes : ReachableE rules es) {t : Nat} {c : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.Final c)))) :
    ∃ j, ActionAt (build es) j (LAction.user (Action.ChainKey c)) := by
  obtain ⟨pre, r, σ, hs, k, hk, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hk
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Gen_Start, Gen_Step, Gen_Stop, Check0, Check, Success] at hm; done)
  simp only [Gen_Stop, List.length_cons, List.length_nil] at hk hf
  match k, hk with
  | 0, _ =>
    simp only [List.getElem_cons_zero, Fact.Final.injEq] at hf
    refine ⟨_, (actionAt_build trace_disjoint es _ _).2 ⟨_, hstep.event, ?_⟩⟩
    simp [Rule.instAt, mkInstance, Gen_Stop, hf]

/-- **The keys of the tokens of `lid` are `fⁿ(kOrig)`.** -/
theorem token_key (hes : ReachableE rules es) {lid kOrig : Bytes} :
    ∀ (t : Nat) k, es[t]? = some (.st (.user (Fact.Loop lid k kOrig))) → ∃ n, k = fpow n kOrig := by
  intro t
  refine Nat.strongRecOn (motive := fun t => ∀ k, es[t]? = some (.st (.user (Fact.Loop lid k kOrig))) →
    ∃ n, k = fpow n kOrig) t ?_
  intro t ih k ht
  rcases tok_origin hes ht with ⟨pre, σ, hs, hstep, -, -, hk, rfl⟩ | ⟨pre, σ, hs, hstep, h1, h2, h3, rfl⟩
  · exact ⟨0, hk⟩
  · obtain ⟨t', rfl, hlt, ht'⟩ := check_step hstep
    rw [h1, h3] at ht'
    obtain ⟨n, hn⟩ := ih t' (by simp [Check]; omega) _ ht'
    exact ⟨n + 1, by rw [← h2, hn]; rfl⟩

/-- A `Check` step: its event, its arguments, and the token it consumes. -/
theorem check_of_loop (hes : ReachableE rules es) {j : Nat} {lid k kOrig : Bytes}
    (hj : ActionAt (build es) j (LAction.user (Action.Loop lid k kOrig))) :
    ∃ pre σ hs, StepAt rules es pre Check σ hs ∧ j = pre.length + Check.nFresh ∧ σ.loopId = lid ∧ σ.k = k ∧
      σ.kOrig = kOrig := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es j _).1 hj
  obtain ⟨pre, r, σ, hs, hstep, rfl, -, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Gen_Start, Gen_Step, Gen_Stop, Check0, Check, Success] at hact; done)
  simp only [Check, List.mem_singleton, Action.Loop.injEq] at hact
  exact ⟨pre, σ, hs, hstep, rfl, hact.1.symm, hact.2.1.symm, hact.2.2.symm⟩

/-- **After a `Check` step with key `k`, the tokens of its `lid` have keys `fⁿ⁺¹(k)`.** -/
theorem after_check (hes : ReachableE rules es) (hl : LinearE es) {pre1 : List (Entry Fact Action)}
    {σ1 : Check.Vars} {hs1 : List Nat} (hst1 : StepAt rules es pre1 Check σ1 hs1) :
    ∀ (t : Nat) k ko, es[t]? = some (.st (.user (Fact.Loop σ1.loopId k ko))) → pre1.length + 1 ≤ t →
      ∃ n, k = fpow (n + 1) σ1.k := by
  have h1 : es[pre1.length + 1]? = some (.st (.user (Fact.Loop σ1.loopId f(σ1.k) σ1.kOrig))) := by
    have := hst1.conc 0 (by simp [Check])
    simpa [Check] using this
  intro t
  refine Nat.strongRecOn (motive := fun t => ∀ k ko, es[t]? = some (.st (.user (Fact.Loop σ1.loopId k ko))) →
    pre1.length + 1 ≤ t → ∃ n, k = fpow (n + 1) σ1.k) t ?_
  intro t ih k ko ht hle
  rcases Nat.eq_or_lt_of_le hle with rfl | hlt
  · rw [h1] at ht
    exact ⟨0, (Fact.Loop.inj (LFact.user.inj (Entry.st.inj (Option.some.inj ht)))).2.1.symm⟩
  rcases tok_origin hes ht with ⟨pre, σ, hs, hstep, hx, -, -, rfl⟩ | ⟨pre, σ, hs, hstep, hp, hk, -, rfl⟩
  · -- `Check0`'s token of `lid` is its first one
    obtain ⟨q, σ', hs', hst', hx', -, hle'⟩ := token_start hes _ _ h1
    obtain ⟨hpq, -, -⟩ := hstep.fresh_unique rule_names_nodup hst' (by decide) (by decide) (hx.symm.trans hx')
    omega
  · obtain ⟨t', rfl, hlt', ht'⟩ := check_step hstep
    rw [hp] at ht'
    rcases Nat.lt_or_ge t' (pre1.length + 1) with hlt2 | hge
    · -- in the chain, `t'` is consumed before the token stored by the step at `pre1`
      obtain ⟨e, ⟨⟨r1, hr1, hl1⟩, -⟩, hle2⟩ := chain hes hl _ t' ⟨_, _, ht'⟩ ⟨_, _, h1⟩ hlt2
      have := (hl e _ 0 0 t' r1 _ hr1 hstep.event hl1
        (by simp [Rule.instAt, mkInstance, Check, Prem.isLinear])).1
      simp [Check] at this hlt
      omega
    · obtain ⟨n, hn⟩ := ih t' (by simp [Check]; omega) _ _ ht' hge
      exact ⟨n + 1, by rw [← hk, hn]; rfl⟩

/-- A `Success` step: its event, its arguments, the token it consumes and the `!Final` fact. -/
theorem success_step (hes : ReachableE rules es) {j : Nat} {lid kOrig : Bytes}
    (hj : ActionAt (build es) j (LAction.user (Action.Success lid kOrig))) :
    ∃ (pre : List (Entry Fact Action)) (σ : Success.Vars) (hs : List Nat) (t tf : Nat),
      StepAt rules es pre Success σ hs ∧ j = pre.length + Success.nFresh ∧ σ.loopId = lid ∧ σ.kOrig = kOrig ∧
      t < pre.length ∧ es[t]? = some (.st (.user (Fact.Loop lid σ.kZero σ.kOrig))) ∧
      (Success.instAt σ hs pre.length).linear[0]? = some t ∧ es[tf]? = some (.st (.user (Fact.Final σ.kZero))) := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es j _).1 hj
  obtain ⟨pre, r, σ, hs, hstep, rfl, -, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Gen_Start, Gen_Step, Gen_Stop, Check0, Check, Success] at hact; done)
  simp only [Success, List.mem_singleton, Action.Success.injEq] at hact
  have hln : hs.length = 2 := by have := hstep.checks.1; simpa [Success] using this
  match hs, hln with
  | [t, tf], _ =>
    obtain ⟨hlt, hf⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [Success]))
    obtain ⟨-, hf1⟩ := hstep.prem _ (List.getElem_mem (n := 1) (by simp [Success]))
    simp only [Success, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_succ, List.getElem_cons_zero,
      Prem.fact] at hlt hf hf1
    exact ⟨pre, σ, [t, tf], t, tf, hstep, rfl, hact.1.symm, hact.2.symm, hlt, by rw [hact.1]; exact hf,
      by simp [Rule.instAt, mkInstance, Success, Prem.isLinear], hf1⟩

end Keys

theorem Helper_Loop_and_success_proof : Helper_Loop_and_success := by
  rintro tr h hlin - lid kOrig k1 k2 x y z ⟨hx, hy, hxy, hz⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨pre, σ, hs, hst, rfl, hlid, hk, hko⟩ := check_of_loop hes hy
  obtain ⟨ri, t1, hri, hli, hlt1, ht1, -⟩ := loop_cons hes hx
  have h1 : es[pre.length + 1]? = some (.st (.user (Fact.Loop lid f(σ.k) σ.kOrig))) := by
    have := hst.conc 0 (by simp [Check])
    simpa [Check, hlid] using this
  rcases Nat.lt_or_ge t1 (pre.length + 1) with hlt | hge
  · obtain ⟨e, ⟨⟨r1, hr1, hl1⟩, -⟩, hle⟩ := chain hes hl _ t1 ⟨_, _, ht1⟩ ⟨_, _, h1⟩ hlt
    have := (hl e x 0 0 t1 r1 ri hr1 hri hl1 hli).1
    simp [Check] at hxy
    omega
  · rw [← hlid] at ht1
    obtain ⟨n, rfl⟩ := after_check hes hl hst t1 _ _ ht1 hge
    rw [← hk]
    exact chainkey_fpow hes _ _ hz

theorem Loop_and_success_proof : Loop_and_success := by
  rintro tr h hlin hR lid k kOrig1 kOrig2 i j ⟨hi, hj⟩
  have hij := Loop_Success_ord_proof tr h hlin hR lid k kOrig1 kOrig2 i j ⟨hi, hj⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨pre, σ, hs, hst, rfl, hlid, hk, hko⟩ := check_of_loop hes hi
  obtain ⟨ps, σs, hss, ts, tf, hsts, rfl, -, -, hlts, hts, hlis, htf⟩ := success_step hes hj
  have h1 : es[pre.length + 1]? = some (.st (.user (Fact.Loop lid f(σ.k) σ.kOrig))) := by
    have := hst.conc 0 (by simp [Check])
    simpa [Check, hlid] using this
  rcases Nat.lt_or_ge ts (pre.length + 1) with hlt | hge
  · obtain ⟨e, ⟨⟨r1, hr1, hl1⟩, -⟩, hle⟩ := chain hes hl _ ts ⟨_, _, hts⟩ ⟨_, _, h1⟩ hlt
    have := (hl e _ 0 0 ts r1 _ hr1 hsts.event hl1 hlis).1
    simp [Check, Success] at this hij
    omega
  · rw [← hlid] at hts
    obtain ⟨n, hn⟩ := after_check hes hl hst ts _ _ hts hge
    obtain ⟨j', hj'⟩ := final_chainkey hes htf
    rw [hn] at hj'
    rw [← hk]
    exact chainkey_fpow hes _ _ hj'

theorem Helper_Success_charn_proof : Helper_Success_charn := by
  rintro tr h - - lid k kOrig x y ⟨hx, hy⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨ri, t, hri, hli, hlt, ht, -⟩ := loop_cons hes hy
  obtain ⟨n, rfl⟩ := token_key hes t k ht
  exact chainkey_fpow hes _ _ hx

theorem Success_charn_proof : Success_charn := by
  rintro tr h - - lid k i hi
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨ps, σs, hss, ts, tf, hsts, rfl, -, hko, hlts, hts, hlis, htf⟩ := success_step hes hi
  obtain ⟨n, hn⟩ := token_key hes ts _ hts
  obtain ⟨j', hj'⟩ := final_chainkey hes htf
  rw [hn, hko] at hj'
  exact chainkey_fpow hes _ _ hj'

end Minimal_HashChain
