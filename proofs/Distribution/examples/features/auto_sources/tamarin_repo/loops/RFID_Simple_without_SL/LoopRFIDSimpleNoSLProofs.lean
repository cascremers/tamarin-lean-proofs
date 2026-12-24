/-
  (The copy `examples/features/auto-sources/tamarin-repo/loops/RFID_Simple-without-SL.spthy`, whose sources
  lemma is commented out; the proofs are those of `Distribution/examples/loops/RFID_Simple/Proofs.lean`.)
  `Device_ToBob` and `Device_Init_Use_Set` of
  `examples/loops/RFID_Simple.spthy`, without hypotheses.

  `GenKey` stores a token `Device_Alice(sk)` for its fresh `sk`; `Alice` consumes it and stores it
  again (logging `Device_Use(sk)`); `DeviceToBob` consumes it (logging `ToBob(sk)`). As in
  `Distribution/examples/loops/Minimal_Loop_Example/Proofs.lean`: `GenKey` comes before every token (induction on its position), and
  the tokens form one chain (`chain_order`, with `Linear`), so `ToBob` consumes the last token, after
  every `Device_Use`.
-/
import Distribution.examples.features.auto_sources.tamarin_repo.loops.RFID_Simple_without_SL.LoopRFIDSimpleNoSL
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin

namespace RFID_Simple

#tamarin_disjointness

section Chain

variable {es : List (Entry Fact Action)}

def tok (es : List (Entry Fact Action)) (sk : Bytes) (t : Nat) : Prop :=
  es[t]? = some (.st (.user (Fact.Device_Alice sk)))

/-- The step at `e` consumes the fact at `t` (as one of its linear premises). -/
def cons (es : List (Entry Fact Action)) (e t : Nat) : Prop :=
  ∃ (ri : RuleInstance Action) (k : Nat), es[e]? = some (.ev ri) ∧ ri.linear[k]? = some t

/-- The `Alice` step at `e` consumes the token at `t` (and stores one at `e + 1`). -/
def aliceAt (es : List (Entry Fact Action)) (sk : Bytes) (e t : Nat) : Prop :=
  cons es e t ∧ t < e ∧ tok es sk t ∧ ∃ ri : RuleInstance Action, es[e]? = some (.ev ri) ∧ ri.rule = "Alice"

theorem tok_origin (hes : ReachableE rules es) {t : Nat} {sk : Bytes} (ht : tok es sk t) :
    (∃ pre σ hs, StepAt rules es pre GenKey σ hs ∧ sk = freshValue (pre.length + 0) 32 ∧
      t = pre.length + GenKey.nFresh + 1 + 1) ∨
    (∃ pre σ hs, StepAt rules es pre Alice σ hs ∧ σ.sk = sk ∧ t = pre.length + Alice.nFresh + 1 + 0) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [GenKey, Alice, DeviceToBob, Select_Left, Select_Right, Decrypt_Left, Decrypt_Right] at hm; done)
  · simp only [GenKey, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ => simp at hf
    | 1, _ =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.Device_Alice.injEq] at hf
      exact .inl ⟨pre, σ, hs, hstep, by (rw [← hf]; try dsimp only [GenKey.sk]; rw [freshVec_get _ _ 0 (by decide)]), rfl⟩
  · simp only [Alice, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.Device_Alice.injEq] at hf
      exact .inr ⟨pre, σ, hs, hstep, hf, rfl⟩

theorem alice_step {pre : List (Entry Fact Action)} {σ : Alice.Vars} {hs : List Nat}
    (hstep : StepAt rules es pre Alice σ hs) : ∃ t, hs = [t] ∧ t < pre.length ∧ tok es σ.sk t := by
  have hln : hs.length = 1 := by have := hstep.checks.1; simpa [Alice] using this
  match hs, hln with
  | [t], _ =>
    obtain ⟨hlt, hf⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [Alice]))
    simp only [Alice, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hlt hf
    exact ⟨t, rfl, hlt, hf⟩

/-- The event of `Device_Use(sk)`: an `Alice` step that consumes a token of `sk`. -/
theorem use_cons (hes : ReachableE rules es) {j : Nat} {sk : Bytes}
    (hj : ActionAt (build es) j (LAction.user (Action.Device_Use sk))) :
    ∃ (ri : RuleInstance Action) (t : Nat), es[j]? = some (.ev ri) ∧ ri.linear[0]? = some t ∧ t < j ∧ tok es sk t ∧
      ri.rule = "Alice" := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es j _).1 hj
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [GenKey, Alice, DeviceToBob, Select_Left, Select_Right, Decrypt_Left, Decrypt_Right] at hact; done)
  simp only [Alice, List.mem_cons, List.not_mem_nil, or_false, Action.Device_Use.injEq, reduceCtorEq, false_or] at hact
  obtain ⟨t, rfl, hlt, ht⟩ := alice_step hstep
  refine ⟨_, t, hri, by simp [Rule.instAt, mkInstance, Alice, Prem.isLinear], by simp [Alice]; omega, ?_,
    by simp [Rule.instAt, mkInstance, Alice]⟩
  rw [hact]; exact ht

/-- The event of `ToBob(sk)`: a `DeviceToBob` step that consumes a token of `sk`. -/
theorem tobob_cons (hes : ReachableE rules es) {j : Nat} {sk : Bytes}
    (hj : ActionAt (build es) j (LAction.user (Action.ToBob sk))) :
    ∃ (ri : RuleInstance Action) (t : Nat), es[j]? = some (.ev ri) ∧ ri.linear[1]? = some t ∧ t < j ∧ tok es sk t ∧
      ri.rule = "DeviceToBob" := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es j _).1 hj
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [GenKey, Alice, DeviceToBob, Select_Left, Select_Right, Decrypt_Left, Decrypt_Right] at hact; done)
  simp only [DeviceToBob, List.mem_singleton, Action.ToBob.injEq] at hact
  have hln : hs.length = 2 := by have := hstep.checks.1; simpa [DeviceToBob] using this
  match hs, hln with
  | [h0, t], _ =>
    obtain ⟨hlt, hf⟩ := hstep.prem _ (List.getElem_mem (n := 1) (by simp [DeviceToBob]))
    simp only [DeviceToBob, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_succ, List.getElem_cons_zero,
      Prem.fact] at hlt hf
    refine ⟨_, t, hri, by simp [Rule.instAt, mkInstance, DeviceToBob, Prem.isLinear], by simp [DeviceToBob]; omega,
      ?_, by simp [Rule.instAt, mkInstance, DeviceToBob]⟩
    rw [hact]; exact hf

/-- **`GenKey` comes before every token of `sk`.** -/
theorem token_genkey (hes : ReachableE rules es) {sk : Bytes} :
    ∀ t, tok es sk t → ∃ pre σ hs, StepAt rules es pre GenKey σ hs ∧ sk = freshValue (pre.length + 0) 32 ∧
      pre.length + GenKey.nFresh + 1 + 1 ≤ t := by
  intro t
  refine Nat.strongRecOn (motive := fun t => tok es sk t → ∃ pre σ hs, StepAt rules es pre GenKey σ hs ∧
    sk = freshValue (pre.length + 0) 32 ∧ pre.length + GenKey.nFresh + 1 + 1 ≤ t) t ?_
  intro t ih ht
  rcases tok_origin hes ht with ⟨pre, σ, hs, hstep, hx, rfl⟩ | ⟨pre, σ, hs, hstep, hx, rfl⟩
  · exact ⟨pre, σ, hs, hstep, hx, Nat.le_refl _⟩
  · obtain ⟨t', rfl, hlt, ht'⟩ := alice_step hstep
    rw [hx] at ht'
    obtain ⟨p, σ', hs', hst, hx', hle⟩ := ih t' (by simp [Alice]; omega) ht'
    exact ⟨p, σ', hs', hst, hx', by simp [Alice]; omega⟩

/-- **The tokens of `sk` form one chain.** -/
theorem chain (hes : ReachableE rules es) (hl : LinearE es) {sk : Bytes} :
    ∀ t2 t1, tok es sk t1 → tok es sk t2 → t1 < t2 → ∃ e, aliceAt es sk e t1 ∧ e < t2 := by
  intro t2 t1 h1 h2 hlt
  obtain ⟨p, σ0, hs0, hst0, hx0, -⟩ := token_genkey hes t1 h1
  refine chain_order (tok := tok es sk) (cons := cons es) (loop := aliceAt es sk)
    (t0 := p.length + GenKey.nFresh + 1 + 1) (fun e t h => ⟨h.1, h.2.1, h.2.2.1⟩) ?_ ?_ ?_ t2 t1 h1 h2 hlt
  · intro t ht
    rcases tok_origin hes ht with ⟨pre, σ, hs, hstep, hx, rfl⟩ | ⟨pre, σ, hs, hstep, hx, rfl⟩
    · obtain ⟨hp, -, -⟩ := hst0.fresh_unique rule_names_nodup hstep (by decide) (by decide) (hx0.symm.trans hx)
      exact .inl (by rw [hp])
    · obtain ⟨t', rfl, hlt', ht'⟩ := alice_step hstep
      rw [hx] at ht'
      refine .inr ⟨pre.length + Alice.nFresh, t', ⟨⟨_, 0, hstep.event, by simp [Rule.instAt, mkInstance, Alice,
        Prem.isLinear]⟩, by simp [Alice]; omega, ht', _, hstep.event, by simp [Rule.instAt, mkInstance, Alice]⟩, rfl⟩
  · intro t ht
    obtain ⟨q, σ', hs', hst', hx', hle⟩ := token_genkey hes t ht
    obtain ⟨hp, -, -⟩ := hst0.fresh_unique rule_names_nodup hst' (by decide) (by decide) (hx0.symm.trans hx')
    omega
  · rintro e e' t ⟨ri, k, hri, hli⟩ ⟨ri', k', hri', hli'⟩
    exact (hl e e' k k' t ri ri' hri hri' hli hli').1

end Chain

theorem names_ne {es : List (Entry Fact Action)} {e : Nat} {ri ri' : RuleInstance Action}
    (h : es[e]? = some (.ev ri)) (h' : es[e]? = some (.ev ri')) (hn : ri.rule ≠ ri'.rule) : False := by
  rw [h] at h'
  simp only [Option.some.injEq, Entry.ev.injEq] at h'
  exact hn (by rw [h'])

/-- Every `Device_Use(sk)` comes before every `ToBob(sk)`. -/
theorem use_before_tobob {tr : ExecTrace} (h : tr.Reachable transition) (hlin : Linear Action tr) {sk : Bytes}
    {i j : Nat} (hi : ActionAt tr i (LAction.user (Action.Device_Use sk)))
    (hj : ActionAt tr j (LAction.user (Action.ToBob sk))) : i < j := by
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨rs, t1, hrs, hls, hlt1, ht1, hns⟩ := tobob_cons hes hj
  obtain ⟨ra, t2, hra, hla, hlt2, ht2, hna⟩ := use_cons hes hi
  rcases Nat.lt_trichotomy t1 t2 with hlt | rfl | hlt
  · obtain ⟨e, ⟨⟨r1, k1, hr1, hl1⟩, -, -, r2, hr2, hn2⟩, -⟩ := chain hes hl t2 t1 ht1 ht2 hlt
    obtain rfl := (hl e j k1 1 t1 r1 rs hr1 hrs hl1 hls).1
    exact (names_ne hr2 hrs (by rw [hn2, hns]; decide)).elim
  · obtain rfl := (hl j i 1 0 t1 rs ra hrs hra hls hla).1
    exact (names_ne hrs hra (by rw [hns, hna]; decide)).elim
  · obtain ⟨e, ⟨⟨r1, k1, hr1, hl1⟩, -, -, -⟩, hle⟩ := chain hes hl t1 t2 ht2 ht1 hlt
    obtain rfl := (hl e i k1 0 t2 r1 ra hr1 hra hl1 hla).1
    omega

theorem Device_ToBob_proof : Device_ToBob := fun _ h hlin _ _ _ hi _ hj => use_before_tobob h hlin hi hj

theorem Device_Init_Use_Set_proof : Device_Init_Use_Set := by
  intro tr h hlin _ sk i hi
  refine ⟨fun _ hj => use_before_tobob h hlin hi hj, ?_⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨ri, t, hri, hli, hlt, ht, -⟩ := use_cons hes hi
  obtain ⟨p, σ, hs, hst, hx, hle⟩ := token_genkey hes t ht
  refine ⟨p.length + GenKey.nFresh, (actionAt_build trace_disjoint es _ _).2 ⟨_, hst.event, ?_⟩, by omega⟩
  simp only [Rule.instAt, mkInstance, GenKey, List.map_cons, List.map_nil, List.mem_singleton, LAction.user.injEq,
    Action.Device_Key.injEq]
  (rw [hx]; try dsimp only [GenKey.sk]; rw [freshVec_get _ _ 0 (by decide)])

end RFID_Simple
