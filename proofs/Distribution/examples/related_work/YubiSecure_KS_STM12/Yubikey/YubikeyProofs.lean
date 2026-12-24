/-
  Design document §16 (D70): `slightly_weaker_invariant`, `no_replay` and
  `Login_invalidates_smaller_counters` of `examples/related_work/YubiSecure_KS_STM12/Yubikey.spthy`,
  without hypotheses.

  `BuyANewYubikey` stores a token `Server(pid, sid, myzero)` for its fresh `pid`; every login step
  (`Server_ReceiveOTP_NewSession`) consumes a token `Server(pid, sid, otc)`, reads `!Smaller(otc, tc)`,
  stores `Server(pid, sid, tc)` and logs `LoginCounter(pid, otc, tc)`. A `!Smaller(x, y)` fact is stored
  by a step that logs `IsSmaller(x, y)`. The tokens of `pid` form one chain (`chain_order`, with
  `Linear`), so every token stored after a login step with counter `tc1` has a counter `c` with
  `IsSmaller(tc1, c)` logged (induction on positions, with the restriction `transitivity`). The three
  lemmas follow with `smaller_implies_unequal`.
-/
import Distribution.examples.related_work.YubiSecure_KS_STM12.Yubikey.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin

namespace Yubikey

#tamarin_disjointness

section Chain

variable {es : List (Entry Fact Action)}

/-- A token of `pid`: a stored `Server(pid, sid, c)`. -/
def tok (es : List (Entry Fact Action)) (pid : Bytes) (t : Nat) : Prop :=
  ∃ sid c, es[t]? = some (.st (.user (Fact.Server pid sid c)))

/-- The step at `e` consumes the fact at `t` (as one of its linear premises). -/
def cons (es : List (Entry Fact Action)) (e t : Nat) : Prop :=
  ∃ (ri : RuleInstance Action) (k : Nat), es[e]? = some (.ev ri) ∧ ri.linear[k]? = some t

/-- The step at `e` consumes the token of `pid` at `t`. -/
def srvAt (es : List (Entry Fact Action)) (pid : Bytes) (e t : Nat) : Prop :=
  cons es e t ∧ t < e ∧ tok es pid t

/-- A stored `Server(pid, sid, c)`: from `BuyANewYubikey` (with `pid` its second fresh value) or from
    a login step. -/
theorem server_origin (hes : ReachableE rules es) {t : Nat} {pid sid c : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.Server pid sid c)))) :
    (∃ pre σ hs, StepAt rules es pre BuyANewYubikey σ hs ∧ pid = freshValue (pre.length + 1) 32 ∧
      t = pre.length + BuyANewYubikey.nFresh + 1 + 2) ∨
    (∃ pre σ hs, StepAt rules es pre Server_ReceiveOTP_NewSession σ hs ∧ σ.pid = pid ∧ σ.sid = sid ∧
      σ.tc = c ∧ t = pre.length + Server_ReceiveOTP_NewSession.nFresh + 1 + 0) := by
  obtain ⟨pre, r, σ, hs, k, hk, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hk
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [InitSucc, StepSucc, SimpleSmaller, ZExtendedSmaller, BuyANewYubikey, Yubikey_Plugin,
    Yubikey_PressButton, Server_ReceiveOTP_NewSession] at hm; done)
  · simp only [BuyANewYubikey, List.length_cons, List.length_nil] at hk hf
    match k, hk with
    | 0, _ => simp at hf
    | 1, _ => simp at hf
    | 2, _ =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.Server.injEq] at hf
      exact .inl ⟨pre, σ, hs, hstep, by (rw [← hf.1]; try dsimp only [BuyANewYubikey.k, BuyANewYubikey.pid, BuyANewYubikey.sid]; rw [freshVec_get _ _ 1 (by decide)]), rfl⟩
    | 3, _ => simp at hf
  · simp only [Server_ReceiveOTP_NewSession, List.length_cons, List.length_nil] at hk hf
    match k, hk with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.Server.injEq] at hf
      exact .inr ⟨pre, σ, hs, hstep, hf.1, hf.2.1, hf.2.2, rfl⟩

/-- The premises of a login step that matter: the token it consumes and the `!Smaller` fact. -/
theorem server_step {pre : List (Entry Fact Action)} {σ : Server_ReceiveOTP_NewSession.Vars} {hs : List Nat}
    (hstep : StepAt rules es pre Server_ReceiveOTP_NewSession σ hs) :
    ∃ t ts : Nat, t < pre.length ∧ es[t]? = some (.st (.user (Fact.Server σ.pid σ.sid σ.otc))) ∧
      es[ts]? = some (.st (.user (Fact.Smaller σ.otc σ.tc))) ∧
      (Server_ReceiveOTP_NewSession.instAt σ hs pre.length).linear[0]? = some t := by
  have hln : hs.length = 4 := by
    have := hstep.checks.1; simpa [Server_ReceiveOTP_NewSession] using this
  match hs, hln with
  | [t, ti, tk, ts], _ =>
    obtain ⟨hlt, hf⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [Server_ReceiveOTP_NewSession]))
    obtain ⟨-, hf3⟩ := hstep.prem _ (List.getElem_mem (n := 3) (by simp [Server_ReceiveOTP_NewSession]))
    simp only [Server_ReceiveOTP_NewSession, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_succ,
      List.getElem_cons_zero, Prem.fact] at hlt hf hf3
    exact ⟨t, ts, hlt, hf, hf3, by simp [Rule.instAt, mkInstance, Server_ReceiveOTP_NewSession, Prem.isLinear]⟩

/-- A stored `!Smaller(x, y)` comes from a step that logs `IsSmaller(x, y)`. -/
theorem smaller_logged (hes : ReachableE rules es) {t : Nat} {x y : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.Smaller x y)))) :
    ∃ e, ActionAt (build es) e (LAction.user (Action.IsSmaller x y)) := by
  obtain ⟨pre, r, σ, hs, k, hk, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hk
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [InitSucc, StepSucc, SimpleSmaller, ZExtendedSmaller, BuyANewYubikey, Yubikey_Plugin,
    Yubikey_PressButton, Server_ReceiveOTP_NewSession] at hm; done)
  · simp only [SimpleSmaller, List.length_cons, List.length_nil] at hk hf
    match k, hk with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.Smaller.injEq] at hf
      obtain ⟨rfl, rfl⟩ := hf
      exact ⟨_, (actionAt_build trace_disjoint es _ _).2 ⟨_, hstep.event, by
        simp [Rule.instAt, mkInstance, SimpleSmaller]⟩⟩
  · simp only [ZExtendedSmaller, List.length_cons, List.length_nil] at hk hf
    match k, hk with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.Smaller.injEq] at hf
      obtain ⟨rfl, rfl⟩ := hf
      exact ⟨_, (actionAt_build trace_disjoint es _ _).2 ⟨_, hstep.event, by
        simp [Rule.instAt, mkInstance, ZExtendedSmaller]⟩⟩

/-- **`BuyANewYubikey` comes before every token of `pid`.** -/
theorem token_buy (hes : ReachableE rules es) {pid : Bytes} :
    ∀ t, tok es pid t → ∃ pre σ hs, StepAt rules es pre BuyANewYubikey σ hs ∧
      pid = freshValue (pre.length + 1) 32 ∧ pre.length + BuyANewYubikey.nFresh + 1 + 2 ≤ t := by
  intro t
  refine Nat.strongRecOn (motive := fun t => tok es pid t → ∃ pre σ hs, StepAt rules es pre BuyANewYubikey σ hs ∧
    pid = freshValue (pre.length + 1) 32 ∧ pre.length + BuyANewYubikey.nFresh + 1 + 2 ≤ t) t ?_
  rintro t ih ⟨sid, c, ht⟩
  rcases server_origin hes ht with ⟨pre, σ, hs, hstep, hx, rfl⟩ | ⟨pre, σ, hs, hstep, hp, -, -, rfl⟩
  · exact ⟨pre, σ, hs, hstep, hx, Nat.le_refl _⟩
  · obtain ⟨t', -, hlt, ht', -, -⟩ := server_step hstep
    rw [hp] at ht'
    obtain ⟨p, σ', hs', hst, hx', hle⟩ := ih t' (by omega) ⟨_, _, ht'⟩
    exact ⟨p, σ', hs', hst, hx', by omega⟩

/-- **The tokens of `pid` form one chain.** -/
theorem chain (hes : ReachableE rules es) (hl : LinearE es) {pid : Bytes} :
    ∀ t2 t1, tok es pid t1 → tok es pid t2 → t1 < t2 → ∃ e, srvAt es pid e t1 ∧ e < t2 := by
  intro t2 t1 h1 h2 hlt
  obtain ⟨p, σ0, hs0, hst0, hx0, -⟩ := token_buy hes t1 h1
  refine chain_order (tok := tok es pid) (cons := cons es) (loop := srvAt es pid)
    (t0 := p.length + BuyANewYubikey.nFresh + 1 + 2) (fun e t h => h) ?_ ?_ ?_ t2 t1 h1 h2 hlt
  · rintro t ⟨sid, c, ht⟩
    rcases server_origin hes ht with ⟨pre, σ, hs, hstep, hx, rfl⟩ | ⟨pre, σ, hs, hstep, hp, -, -, rfl⟩
    · obtain ⟨hp, -, -⟩ := hst0.fresh_unique rule_names_nodup hstep (by decide) (by decide) (hx0.symm.trans hx)
      exact .inl (by rw [hp])
    · obtain ⟨t', -, hlt', ht', -, hli⟩ := server_step hstep
      rw [hp] at ht'
      exact .inr ⟨pre.length + Server_ReceiveOTP_NewSession.nFresh, t',
        ⟨⟨_, 0, hstep.event, hli⟩, by omega, _, _, ht'⟩, rfl⟩
  · intro t ht
    obtain ⟨q, σ', hs', hst', hx', hle⟩ := token_buy hes t ht
    obtain ⟨hp, -, -⟩ := hst0.fresh_unique rule_names_nodup hst' (by decide) (by decide) (hx0.symm.trans hx')
    omega
  · rintro e e' t ⟨ri, k, hri, hli⟩ ⟨ri', k', hri', hli'⟩
    exact (hl e e' k k' t ri ri' hri hri' hli hli').1

/-- **After a login step with counter `tc1`, every token of its `pid` has a counter `c` with
    `IsSmaller(tc1, c)` logged.** -/
theorem after_login (hes : ReachableE rules es) (hl : LinearE es) (htr : transitivity (build es))
    {pre1 : List (Entry Fact Action)} {σ1 : Server_ReceiveOTP_NewSession.Vars} {hs1 : List Nat}
    (hst1 : StepAt rules es pre1 Server_ReceiveOTP_NewSession σ1 hs1) :
    ∀ t sid c, es[t]? = some (.st (.user (Fact.Server σ1.pid sid c))) → pre1.length + 1 < t →
      ∃ e, ActionAt (build es) e (LAction.user (Action.IsSmaller σ1.tc c)) := by
  have h1 : es[pre1.length + 1]? = some (.st (.user (Fact.Server σ1.pid σ1.sid σ1.tc))) := by
    have := hst1.conc 0 (by simp [Server_ReceiveOTP_NewSession])
    simpa [Server_ReceiveOTP_NewSession] using this
  intro t
  refine Nat.strongRecOn (motive := fun t => ∀ sid c, es[t]? = some (.st (.user (Fact.Server σ1.pid sid c))) →
    pre1.length + 1 < t → ∃ e, ActionAt (build es) e (LAction.user (Action.IsSmaller σ1.tc c))) t ?_
  intro t ih sid c ht hlt
  rcases server_origin hes ht with ⟨pre, σ, hs, hstep, hx, rfl⟩ | ⟨pre, σ, hs, hstep, hp, -, hc, rfl⟩
  · -- the first token of `pid` comes before the token stored by the login step
    obtain ⟨q, σ', hs', hst', hx', hle⟩ := token_buy hes _ ⟨_, _, h1⟩
    obtain ⟨hpq, -, -⟩ := hstep.fresh_unique rule_names_nodup hst' (by decide) (by decide) (hx.symm.trans hx')
    omega
  · obtain ⟨t', ts, hlt', ht', hsm, hli⟩ := server_step hstep
    obtain ⟨e0, he0⟩ := smaller_logged hes hsm
    rw [hc] at he0
    rw [hp] at ht'
    rcases Nat.lt_trichotomy t' (pre1.length + 1) with hlt2 | rfl | hlt2
    · -- in the chain, `t'` is consumed before the token stored by the login step
      obtain ⟨e, ⟨⟨r1, k1, hr1, hl1⟩, -, -⟩, hle⟩ := chain hes hl _ t' ⟨_, _, ht'⟩ ⟨_, _, h1⟩ hlt2
      have := (hl e _ k1 0 t' r1 _ hr1 hstep.event hl1 hli).1
      omega
    · rw [h1] at ht'
      have he := (Fact.Server.inj (LFact.user.inj (Entry.st.inj (Option.some.inj ht')))).2.2
      rw [← he] at he0
      exact ⟨e0, he0⟩
    · obtain ⟨e1, he1⟩ := ih t' (by omega) _ _ ht' hlt2
      exact htr e1 e0 σ1.tc σ.otc c ⟨he1, he0⟩

/-- Two login steps of the same `pid`: the later counter is larger. -/
theorem smaller_of_lt (hes : ReachableE rules es) (hl : LinearE es) (htr : transitivity (build es))
    {pre1 pre2 : List (Entry Fact Action)} {σ1 σ2 : Server_ReceiveOTP_NewSession.Vars} {hs1 hs2 : List Nat}
    (hst1 : StepAt rules es pre1 Server_ReceiveOTP_NewSession σ1 hs1)
    (hst2 : StepAt rules es pre2 Server_ReceiveOTP_NewSession σ2 hs2) (hp : σ2.pid = σ1.pid)
    (hlt : pre1.length < pre2.length) :
    ∃ e, ActionAt (build es) e (LAction.user (Action.IsSmaller σ1.tc σ2.tc)) := by
  have h2 : es[pre2.length + 1]? = some (.st (.user (Fact.Server σ1.pid σ2.sid σ2.tc))) := by
    have := hst2.conc 0 (by simp [Server_ReceiveOTP_NewSession])
    simpa [Server_ReceiveOTP_NewSession, hp] using this
  exact after_login hes hl htr hst1 _ _ _ h2 (by omega)

/-- The event logging `a` comes from a step of `r` at `pre`. -/
theorem step_of (hes : ReachableE rules es) {j : Nat} {a : Action}
    (hj : ActionAt (build es) j (LAction.user a)) :
    ∃ pre r σ hs, StepAt rules es pre r σ hs ∧ j = pre.length + r.nFresh ∧
      a ∈ r.actions σ (freshVec pre.length r.nFresh) := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es j _).1 hj
  obtain ⟨pre, r, σ, hs, hstep, hj, -, hact⟩ := user_action_origin hes hri hmem
  exact ⟨pre, r, σ, hs, hstep, hj, hact⟩

/-- `LoginCounter(pid, otc, tc)` is logged by a login step. -/
theorem counter_step (hes : ReachableE rules es) {j : Nat} {pid otc tc : Bytes}
    (hj : ActionAt (build es) j (LAction.user (Action.LoginCounter pid otc tc))) :
    ∃ pre σ hs, StepAt rules es pre Server_ReceiveOTP_NewSession σ hs ∧ j = pre.length ∧ σ.pid = pid ∧
      σ.otc = otc ∧ σ.tc = tc := by
  obtain ⟨pre, r, σ, hs, hstep, rfl, hact⟩ := step_of hes hj
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [InitSucc, StepSucc, SimpleSmaller, ZExtendedSmaller, BuyANewYubikey, Yubikey_Plugin,
    Yubikey_PressButton, Server_ReceiveOTP_NewSession] at hact; done)
  simp only [Server_ReceiveOTP_NewSession, List.mem_cons, List.not_mem_nil, or_false, Action.LoginCounter.injEq,
    reduceCtorEq, false_or] at hact
  exact ⟨pre, σ, hs, hstep, by simp [Server_ReceiveOTP_NewSession], hact.1.symm, hact.2.1.symm, hact.2.2.symm⟩

/-- `Login(pid, sid, x, otp)` is logged by a login step. -/
theorem login_step (hes : ReachableE rules es) {j : Nat} {pid sid x otp : Bytes}
    (hj : ActionAt (build es) j (LAction.user (Action.Login pid sid x otp))) :
    ∃ pre σ hs, StepAt rules es pre Server_ReceiveOTP_NewSession σ hs ∧ j = pre.length ∧ σ.pid = pid ∧
      σ.tc = x := by
  obtain ⟨pre, r, σ, hs, hstep, rfl, hact⟩ := step_of hes hj
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [InitSucc, StepSucc, SimpleSmaller, ZExtendedSmaller, BuyANewYubikey, Yubikey_Plugin,
    Yubikey_PressButton, Server_ReceiveOTP_NewSession] at hact; done)
  simp only [Server_ReceiveOTP_NewSession, List.mem_cons, List.not_mem_nil, or_false, Action.Login.injEq,
    reduceCtorEq] at hact
  exact ⟨pre, σ, hs, hstep, by simp [Server_ReceiveOTP_NewSession], hact.1.symm, hact.2.2.1.symm⟩

end Chain

theorem slightly_weaker_invariant_proof : slightly_weaker_invariant := by
  rintro tr h hlin ⟨htr, -, -, -⟩ pid otc1 tc1 otc2 tc2 t1 t2 ⟨h1, h2⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  rcases Nat.lt_trichotomy t1 t2 with hlt | rfl | hlt
  · obtain ⟨pre1, σ1, hs1, hst1, rfl, hp1, -, hc1⟩ := counter_step hes h1
    obtain ⟨pre2, σ2, hs2, hst2, rfl, hp2, -, hc2⟩ := counter_step hes h2
    obtain ⟨e, he⟩ := smaller_of_lt hes hl htr hst1 hst2 (hp2.trans hp1.symm) hlt
    rw [hc1, hc2] at he
    exact .inl ⟨hlt, e, he⟩
  · exact .inr (.inr rfl)
  · exact .inr (.inl hlt)

theorem Login_invalidates_smaller_counters_proof : Login_invalidates_smaller_counters := by
  rintro tr h hlin ⟨htr, hne, -, -⟩ pid otc1 tc1 otc2 tc2 t1 t2 t3 ⟨h1, h2, h3⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨pre1, σ1, hs1, hst1, rfl, hp1, -, hc1⟩ := counter_step hes h1
  obtain ⟨pre2, σ2, hs2, hst2, rfl, hp2, -, hc2⟩ := counter_step hes h2
  rcases Nat.lt_trichotomy pre1.length pre2.length with hlt | heq | hlt
  · exact hlt
  · have := hst1.conc_eq hst2 heq 0 (by simp [Server_ReceiveOTP_NewSession]) (by simp [Server_ReceiveOTP_NewSession])
    have he : σ1.tc = σ2.tc := (Fact.Server.inj (by simpa [Server_ReceiveOTP_NewSession] using this)).2.2
    rw [← hc1, he, hc2] at h3
    exact (hne ⟨_, _, h3⟩).elim
  · obtain ⟨e, he⟩ := smaller_of_lt hes hl htr hst2 hst1 (hp1.trans hp2.symm) hlt
    rw [hc1, hc2] at he
    obtain ⟨t4, h4⟩ := htr _ _ _ _ _ ⟨h3, he⟩
    exact (hne ⟨_, _, h4⟩).elim

theorem no_replay_proof : no_replay := by
  rintro tr h hlin ⟨htr, hne, -, -⟩ ⟨i, j, pid, sid, x, otp1, otp2, h1, h2, hij⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨pre1, σ1, hs1, hst1, rfl, hp1, hc1⟩ := login_step hes h1
  obtain ⟨pre2, σ2, hs2, hst2, rfl, hp2, hc2⟩ := login_step hes h2
  rcases Nat.lt_trichotomy pre1.length pre2.length with hlt | heq | hlt
  · obtain ⟨e, he⟩ := smaller_of_lt hes hl htr hst1 hst2 (hp2.trans hp1.symm) hlt
    rw [hc1, hc2] at he
    exact hne ⟨_, _, he⟩
  · exact hij heq
  · obtain ⟨e, he⟩ := smaller_of_lt hes hl htr hst2 hst1 (hp1.trans hp2.symm) hlt
    rw [hc1, hc2] at he
    exact hne ⟨_, _, he⟩

end Yubikey
