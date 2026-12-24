/- Proofs about `Google2Step_MA.spthy` read with `-D=infallible`
(`examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/AuthenticationProtocols/Google2Step_MA+infallible.spthy`).

Tamarin's proofs of the lemmas below hold of this configuration only: the file's proofs do not
give them (design decision D415). Each is proved in the DyLean model that `#tamarin_dylean`
derives from the configuration's theory, with Bob DyLean's method: `<lemma>_model` follows a
trace back through the rule instances that logged its actions and concluded their premises, and
uses the restrictions; `<lemma>_proof` carries it to Tamarin's semantics with the model's
`semantics_iff`, which `#tamarin_model_correspondence` proves for this theory. -/
import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.Google2Step_MA.Variants.infallible.Theory
import TamarinDyLean.DyLeanProof
import TamarinDyLean.Traces.Origin
import TamarinDyLean.ProtocolProofs.Secrecy

#tamarin_dylean Google2Step_MA_infallible.deep as Google2Step_MA_infallible.DyLean

namespace Google2Step_MA_infallible.DyLean
#tamarin_model_correspondence
end Google2Step_MA_infallible.DyLean

namespace Google2Step_MA_infallible
open Tamarin Tamarin.Semantics TamarinDyLean DY

/-- The rules' data, unfolded: premises, actions and conclusions of an instance as `DFact`s. -/
syntax "unfold_rules" (Lean.Parser.Tactic.location)? : tactic

set_option hygiene false in
macro_rules
  | `(tactic| unfold_rules $[$loc]?) => `(tactic| simp (config := {decide := true}) [Rule.model,
      H_fresh.deep, H_send.deep, H_receive.deep, H_send_S.deep, H_receive_S.deep, H_send_S2.deep,
      H_send_S3.deep, H_send_S4.deep, H_receive_S2.deep, H_receive_S4.deep, ChanOut_S.deep,
      ChanIn_S.deep, ChanOut_C.deep, ChanIn_C.deep, ChanIn_CAdv.deep, ChanOut_A.deep,
      ChanIn_A.deep, passworddistribution.deep, Setup.deep, D_3.deep, S_2.deep, S_6.deep, H_1.deep,
      H_4.deep, Rule.premE, Rule.factE, Prem.fact, Term.ev, Term.evs, Rule.env, Rule.frVars,
      List.idxOf?, List.findIdx?, List.findIdx?.go] $[$loc]?)

/-- The rule of a step: one of the theory's rules. -/
syntax "rule_cases" ident : tactic

set_option hygiene false in
macro_rules
  | `(tactic| rule_cases $h) => `(tactic| (simp only [deep, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at $h:ident; rcases $h:ident with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl))

/-- `pair` is a free symbol of the theory: equal pairs have equal components. -/
theorem pair_inj {a b c d : Bytes} (h : appN sig "pair" [a, b] = appN sig "pair" [c, d]) : a = c ∧ b = d := by
  rw [appN_of_freeSymN sig (f := "pair") (by decide), appN_of_freeSymN sig (f := "pair") (by decide)] at h
  simpa using (node_inj h).2

/-- Public constants are equal only if their names are. -/
@[simp] theorem pub_eq_iff {s t : String} : pub s = pub t ↔ s = t := ⟨pub_inj, fun h => h ▸ rfl⟩

/-- Applications of free symbols are equal only if the symbols and the arguments are. -/
@[simp] theorem free_eq_iff {f g : String} {xs ys : List Bytes} (hf : freeSymN sig f = true)
    (hg : freeSymN sig g = true) : appN sig f xs = appN sig g ys ↔ f = g ∧ xs = ys := by
  rw [appN_of_freeSymN sig hf, appN_of_freeSymN sig hg]
  exact ⟨node_inj, fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩

/-- An application of a free symbol is not a public constant. -/
@[simp] theorem free_ne_pub {f s : String} {xs : List Bytes} (hf : freeSymN sig f = true) :
    appN sig f xs = pub s ↔ False := by
  rw [appN_of_freeSymN sig hf, iff_false]
  intro h
  have := congrArg (fun b => (Literal.bytesToLiteral b : Option ByteArray)) h
  simp only [pub, Literal.bytesToLiteral_literalToBytes, DyLean.bytes_disjoint.lit_node] at this
  cases this

/-- A public constant is not an application of a free symbol. -/
@[simp] theorem pub_ne_free {f s : String} {xs : List Bytes} (hf : freeSymN sig f = true) :
    pub s = appN sig f xs ↔ False :=
  ⟨fun h => (free_ne_pub hf).1 h.symm, False.elim⟩

theorem rule_names_nodup : ((List.map (Rule.model deep.sig) deep.rules).map Tamarin.Rule.name).Nodup := by
  decide +kernel

/-- The signature has only the builtins' equations. -/
theorem sig_builtin : BuiltinOnly sig :=
  .merge (.merge (.merge (.merge .pairing .signing) .asymmetricEncryption) .hashing) (.of_nil rfl)

/-- The attacker of the model is the attacker of the signature. -/
theorem attacker_exact : Tamarin.AttackerExact sig := ⟨DyLean.attacker_iff, DyLean.base_iff⟩

/-- Values that do not reveal the fresh value at `t`. -/
abbrev SafeS (t : Nat) : Bytes → Prop := Safe (· = freshValue t 32) (fun _ => True)

theorem safeS_pub (t : Nat) (a : String) : SafeS t (pub a) := by
  refine .atom _ (DyLean.bytes_disjoint.app_lit _) (fun h => ?_)
  have := congrArg (fun b => (Literal.bytesToLiteral b : Option ByteArray)) h
  simp [pub, Literal.bytesToLiteral_literalToBytes, DyLean.bytes_disjoint.lit_rnd] at this

theorem not_safeS (t : Nat) : ¬ SafeS t (freshValue t 32) := fun h =>
  h.not_sec (fun b hb => by rw [hb]; exact DyLean.bytes_disjoint.app_rnd _ _) rfl

theorem safeS_pair {t : Nat} {a b : Bytes} : SafeS t (appN sig "pair" [a, b]) ↔ SafeS t a ∧ SafeS t b := by
  rw [appN_of_freeSymN sig (f := "pair") (by decide)]
  exact ⟨Safe.pair, fun ⟨ha, hb⟩ => Safe.node2 _ ha hb⟩

theorem safeS_m {t : Nat} {a : Bytes} : SafeS t (appN sig "m" [a]) ↔ SafeS t a := by
  rw [appN_of_freeSymN sig (f := "m") (by decide)]
  refine ⟨fun h => ?_, fun h => .app _ _ (by simpa using h)⟩
  rcases h.node_inv rfl with hargs | hf | ⟨hf, -⟩ | ⟨hf, -⟩ | ⟨hf, -⟩
  · exact hargs _ (by simp)
  all_goals simp at hf

/-- A fresh value of another step than the step at `pre0` is not that step's first fresh value. -/
theorem fresh_safe {es pre0 : List (Entry DFact DFact)} {ru0 : Tamarin.Semantics.Rule}
    {σ0 : (Rule.model sig ru0).Vars} {hs0 : List Nat}
    (hstep0 : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre0 (Rule.model sig ru0) σ0 hs0)
    (hj : 0 < (Rule.model sig ru0).nFresh)
    {pre : List (Entry DFact DFact)} {r : Tamarin.Rule DFact DFact} {σ : r.Vars} {hs : List Nat}
    (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre r σ hs)
    (hr : r.name ≠ ru0.name ∨ pre.length ≠ pre0.length) {i : Nat}
    (hi : i < r.nFresh) : SafeS pre0.length ((freshVec pre.length r.nFresh)[i]) := by
  rw [hstep.fresh i hi]
  refine .atom _ (DyLean.bytes_disjoint.app_rnd _ _) (fun he => ?_)
  obtain ⟨hl, rfl, -⟩ := hstep.fresh_unique rule_names_nodup hstep0 (j := 0) hi hj he
  rcases hr with hr | hr
  · exact hr rfl
  · exact hr hl

/-- The first fresh value of a step is a fresh value of a step. -/
theorem secret_fresh {es pre0 : List (Entry DFact DFact)} {ru0 : Tamarin.Semantics.Rule}
    {σ0 : (Rule.model sig ru0).Vars} {hs0 : List Nat}
    (hstep0 : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre0 (Rule.model sig ru0) σ0 hs0)
    (hj : 0 < (Rule.model sig ru0).nFresh) :
    ∀ b, b = freshValue pre0.length 32 → FreshAt (List.map (Rule.model deep.sig) deep.rules) es b := by
  intro b hb
  subst hb
  exact hstep0.freshAt (i := 0) hj

/-- The value of a public variable of a step is a public name. -/
theorem pub_of_step {es pre : List (Entry DFact DFact)} {ru : Tamarin.Semantics.Rule}
    {σ : (Rule.model sig ru).Vars} {hs : List Nat}
    (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre (Rule.model sig ru) σ hs)
    {v : Tamarin.Semantics.Var} (hv : v ∈ ru.varsS) (hpub : v.sort = .pub) : isPub (σ v) = true := by
  have hwf : ru.wf sig σ := hstep.wf
  have h := hwf.2 v hv
  rw [hpub] at h
  exact h

/-- The value of a public variable of a step is safe. -/
theorem pub_safe {es pre : List (Entry DFact DFact)} {ru : Tamarin.Semantics.Rule}
    {σ : (Rule.model sig ru).Vars} {hs : List Nat}
    (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre (Rule.model sig ru) σ hs)
    {v : Tamarin.Semantics.Var} (hv : v ∈ ru.varsS) (hpub : v.sort = .pub) (t : Nat) : SafeS t (σ v) :=
  Safe.pub DyLean.bytes_disjoint (fun _ hb => ⟨t, 32, hb⟩) (pub_of_step hstep hv hpub)

/-- A pair is not a public name. -/
theorem pair_not_pub {a b : Bytes} : isPub (appN sig "pair" [a, b]) = false := by
  rw [appN_of_freeSymN sig (f := "pair") (by decide)]
  simp [isPub, DyLean.bytes_disjoint.lit_node]

/-- An action of a step is logged at the step's event. -/
theorem act_of_step {es pre : List (Entry DFact DFact)} {r : Tamarin.Rule DFact DFact} {σ : r.Vars}
    {hs : List Nat} (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre r σ hs)
    {a : DFact} (ha : a ∈ r.actions σ (freshVec pre.length r.nFresh)) :
    ActionAt (build es) (pre.length + r.nFresh) (LAction.user a) :=
  (actionAt_build DyLean.trace_disjoint es _ _).2 ⟨_, hstep.event, by
    simp only [Rule.instAt, mkInstance, List.mem_map, LAction.user.injEq]; exact ⟨a, ha, rfl⟩⟩

theorem safeS_code {t : Nat} {a : Bytes} : SafeS t (appN sig "code" [a]) ↔ SafeS t a := by
  rw [appN_of_freeSymN sig (f := "code") (by decide)]
  refine ⟨fun h => ?_, fun h => .app _ _ (by simpa using h)⟩
  rcases h.node_inv rfl with hargs | hf | ⟨hf, -⟩ | ⟨hf, -⟩ | ⟨hf, -⟩
  · exact hargs _ (by simp)
  all_goals simp at hf

theorem safeS_pw {t : Nat} {a : Bytes} : SafeS t (appN sig "pw" [a]) ↔ SafeS t a := by
  rw [appN_of_freeSymN sig (f := "pw") (by decide)]
  refine ⟨fun h => ?_, fun h => .app _ _ (by simpa using h)⟩
  rcases h.node_inv rfl with hargs | hf | ⟨hf, -⟩ | ⟨hf, -⟩ | ⟨hf, -⟩
  · exact hargs _ (by simp)
  all_goals simp at hf

/-- What the facts may carry of the secret `~c` of the `S_2` step at `t`: `code(~c)` travels
    only to the device `D0` and on to the human `'Human'`, together with the message `mS`. -/
def FInv (t : Nat) (D0 mS : Bytes) (f : DFact) : Prop :=
  (f.name = "HK" ∨ f.name = "Password" ∨ f.name = "AgSt_H0" → SafeS t (f.args.getD 2 (pub ""))) ∧
  (f.name = "Out_S" ∨ f.name = "Sec" ∨ f.name = "In_S" →
    SafeS t (f.args.getD 3 (pub "")) ∨
      (f.args.getD 1 (pub "") = pub "Human" ∧
        f.args.getD 3 (pub "") = appN sig "pair" [appN sig "code" [freshValue t 32], mS])) ∧
  (f.name = "Out_C" ∨ f.name = "In_C" →
    SafeS t (f.args.getD 3 (pub "")) ∨
      (f.args.getD 1 (pub "") = D0 ∧
        f.args.getD 3 (pub "") = appN sig "pair" [appN sig "code" [freshValue t 32], mS])) ∧
  (f.name = "Conf" →
    SafeS t (f.args.getD 2 (pub "")) ∨
      (f.args.getD 0 (pub "") = D0 ∧
        f.args.getD 2 (pub "") = appN sig "pair" [appN sig "code" [freshValue t 32], mS]))

/-- **The facts' invariant**, while the messages sent are safe. -/
theorem fact_inv {es : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es)
    (hInf : ∀ (x : Nat), ¬ActionAt (build es) x (LAction.user (⟨"H", false, [pub "Human"]⟩ : DFact)))
    (hDev : ∀ (b b_1 b_2 : Bytes) (n n_1 : Nat),
      ActionAt (build es) n (LAction.user (⟨"Device", false, [b, b_2]⟩ : DFact)) →
      ActionAt (build es) n_1 (LAction.user (⟨"Device", false, [b_1, b_2]⟩ : DFact)) → b = b_1)
    {pre2 : List (Entry DFact DFact)} {σ2 : (Rule.model sig S_2.deep).Vars} {hs2 : List Nat}
    (hstep2 : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre2 (Rule.model sig S_2.deep) σ2 hs2)
    (hDev0 : ∃ i, ActionAt (build es) i (LAction.user (⟨"Device", false, [pub "Human", σ2 ⟨"D",
    .pub⟩]⟩ : DFact)))
    {N : Nat} (hmsg : ∀ n m, n < N → es[n]? = some (.net m) → SafeS pre2.length m) :
    ∀ g, g < N → ∀ f, es[g]? = some (.st (.user f)) → FInv pre2.length (σ2 ⟨"D", .pub⟩)
        (appN sig "m" [σ2 ⟨"m", .fresh⟩]) f := by
  intro g
  induction g using Nat.strongRecOn with
  | _ g ih => ?_
  intro hg f hf
  obtain ⟨pre, r, σ, hs, c, hc, hstep, rfl, hk⟩ := fact_origin hes hf
  suffices hall : ∀ f ∈ r.concs σ (freshVec pre.length r.nFresh), FInv pre2.length (σ2 ⟨"D", .pub⟩)
      (appN sig "m" [σ2 ⟨"m", .fresh⟩]) f from
    hall _ (List.getElem_mem hc)
  have hin : ∀ q x, q < pre.length → es[q]? = some (.st (.In x)) → SafeS pre2.length x :=
    fun q x hq hx => Safe.of_in DyLean.trace_disjoint attacker_exact DyLean.bytes_disjoint sig_builtin rfl hes
      (secret_fresh hstep2 (by decide)) hx (fun n m hn h' => hmsg n m (by omega) h')
  have hinv : ∀ q f, q < pre.length → es[q]? = some (.st (.user f)) → FInv pre2.length (σ2 ⟨"D", .pub⟩)
      (appN sig "m" [σ2 ⟨"m", .fresh⟩]) f :=
    fun q f hq hf => ih q (by omega) (by omega) f hf
  have hm := hstep.mem
  rule_cases hm
  all_goals try (unfold_rules; simp (config := {decide := true}) [FInv]; done)
  all_goals unfold_rules
  all_goals simp (config := {decide := true}) [FInv, safeS_pair, safeS_m, safeS_pub, safeS_code, safeS_pw]
  all_goals have hlen := hstep.checks.1
  all_goals unfold_rules at hlen
  all_goals rcases hs with _ | ⟨g_0, _ | ⟨g_1, _ | ⟨g_2, _ | ⟨g_3, _ | ⟨g_4, hs⟩⟩⟩⟩⟩
  all_goals try (simp at hlen; done)
  all_goals try (simp only [List.length_cons, List.length_nil] at hlen; omega)
  all_goals have hp := hstep.prem
  all_goals unfold_rules at hp

  -- H_fresh: its own fresh value
  · exact fresh_safe hstep2 (by decide) hstep (.inl (by decide)) (i := 0) (by decide)
  -- H_receive: a received message
  · obtain ⟨hlt, hIn⟩ := hp
    exact (safeS_pair.1 (hin _ _ hlt hIn)).2
  -- H_send_S: a known value
  · obtain ⟨hlt, h0⟩ := hp
    have i0 := hinv _ _ hlt h0
    simp (config := {decide := true}) [FInv, safeS_pub] at i0
    simp [i0]
  -- H_receive_S: not by `'Human'` (infallible)
  · obtain ⟨hlt, h0⟩ := hp
    have i0 := hinv _ _ hlt h0
    simp (config := {decide := true}) [FInv] at i0
    rcases i0 with h | ⟨hH, -⟩
    · exact h
    · exact absurd (act_of_step hstep (a := ⟨"H", false, [pub "Human"]⟩) (by unfold_rules; simp [hH]))
        (hInf _)
  -- H_send_S2
  · obtain ⟨⟨hlt0, h0⟩, hlt1, h1⟩ := hp
    have i0 := hinv _ _ hlt0 h0
    simp (config := {decide := true}) [FInv, safeS_pub] at i0
    have i1 := hinv _ _ hlt1 h1
    simp (config := {decide := true}) [FInv, safeS_pub] at i1
    simp [i0, i1]
  -- H_send_S3
  · obtain ⟨⟨hlt0, h0⟩, ⟨hlt1, h1⟩, hlt2, h2⟩ := hp
    have i0 := hinv _ _ hlt0 h0
    simp (config := {decide := true}) [FInv, safeS_pub] at i0
    have i1 := hinv _ _ hlt1 h1
    simp (config := {decide := true}) [FInv, safeS_pub] at i1
    have i2 := hinv _ _ hlt2 h2
    simp (config := {decide := true}) [FInv, safeS_pub] at i2
    simp [i0, i1, i2]
  -- H_send_S4
  · obtain ⟨⟨hlt0, h0⟩, ⟨hlt1, h1⟩, ⟨hlt2, h2⟩, hlt3, h3⟩ := hp
    have i0 := hinv _ _ hlt0 h0
    simp (config := {decide := true}) [FInv, safeS_pub] at i0
    have i1 := hinv _ _ hlt1 h1
    simp (config := {decide := true}) [FInv, safeS_pub] at i1
    have i2 := hinv _ _ hlt2 h2
    simp (config := {decide := true}) [FInv, safeS_pub] at i2
    have i3 := hinv _ _ hlt3 h3
    simp (config := {decide := true}) [FInv, safeS_pub] at i3
    simp [i0, i1, i2, i3]
  -- H_receive_S2: not by `'Human'` (infallible)
  · obtain ⟨hlt, h0⟩ := hp
    have i0 := hinv _ _ hlt h0
    simp (config := {decide := true}) [FInv, safeS_pair] at i0
    rcases i0 with h | ⟨hH, -⟩
    · exact h
    · exact absurd (act_of_step hstep (a := ⟨"H", false, [pub "Human"]⟩) (by unfold_rules; simp [hH]))
        (hInf _)
  -- H_receive_S4: a four-tuple is not the secret's pair
  · obtain ⟨hlt, h0⟩ := hp
    have i0 := hinv _ _ hlt h0
    simp (config := {decide := true}) [FInv, safeS_pair] at i0
    exact i0
  -- ChanOut_S, ChanIn_S, ChanOut_C: the premise's invariant
  · obtain ⟨hlt, h0⟩ := hp
    have i0 := hinv _ _ hlt h0
    simp (config := {decide := true}) [FInv] at i0
    exact i0
  · obtain ⟨hlt, h0⟩ := hp
    have i0 := hinv _ _ hlt h0
    simp (config := {decide := true}) [FInv] at i0
    exact i0
  · obtain ⟨hlt, h0⟩ := hp
    have i0 := hinv _ _ hlt h0
    simp (config := {decide := true}) [FInv] at i0
    exact i0
  -- ChanIn_C
  · obtain ⟨⟨hlt0, h0⟩, -, -⟩ := hp
    have i0 := hinv _ _ hlt0 h0
    simp (config := {decide := true}) [FInv, safeS_pub] at i0
    exact i0
  -- ChanIn_CAdv: a received message
  · obtain ⟨hlt, hIn⟩ := hp
    have h := hin _ _ hlt hIn
    simp only [safeS_pair] at h
    exact .inl h.2.2.2
  -- passworddistribution: its own fresh value
  · exact fresh_safe hstep2 (by decide) hstep (.inl (by decide)) (i := 0) (by decide)
  -- Setup: public names, a password and its own fresh value
  · obtain ⟨hlt, h0⟩ := hp
    have i0 := hinv _ _ hlt h0
    simp (config := {decide := true}) [FInv, safeS_pub] at i0
    repeat' apply And.intro
    all_goals first
      | exact i0
      | exact pub_safe hstep (by decide) rfl _
      | exact fresh_safe hstep2 (by decide) hstep (.inl (by decide)) (i := 0) (by decide)
  -- D_3: the device of the secret belongs to `'Human'` (Device)
  · obtain ⟨⟨hlt0, hAg⟩, hlt1, h1⟩ := hp
    have i1 := hinv _ _ hlt1 h1
    simp (config := {decide := true}) [FInv, safeS_pair, safeS_m, safeS_pub, safeS_code] at i1
    rcases i1 with h | ⟨hD, hx⟩
    · exact .inl h
    right
    refine ⟨?_, hx⟩
    obtain ⟨pre0, r0, σ0, hs0, c0, hc0, hstep0, hf0, -⟩ := fact_origin hes hAg
    have hm0 := hstep0.mem
    rule_cases hm0
    all_goals (have hmem : _ ∈ _ := List.getElem_mem hc0; rw [hf0] at hmem)
    all_goals try (unfold_rules at hmem; done)
    all_goals unfold_rules at hmem
    obtain ⟨hD0, hH0⟩ := hmem
    have hdev := act_of_step hstep0 (a := ⟨"Device", false, [σ0 ⟨"H", .pub⟩, σ0 ⟨"D", .pub⟩]⟩)
        (by unfold_rules)
    rw [← hD0, hD] at hdev
    obtain ⟨i, hi⟩ := hDev0
    rw [hH0]
    exact hDev _ _ _ _ _ hdev hi
  -- S_2: the step of the secret, or another fresh value
  · obtain ⟨⟨hlt0, h0⟩, hlt1, hIn⟩ := hp
    by_cases hl : pre.length = pre2.length
    · right
      have he := hstep.conc_eq hstep2 hl 1 (by unfold_rules) (by unfold_rules)
      unfold_rules at he
      obtain ⟨-, hD, hfv, hm⟩ := he
      exact ⟨hD, hfv.trans (hstep2.fresh 0 (by decide)), hm⟩
    · left
      have hm := hin _ _ hlt1 hIn
      simp only [safeS_pair, safeS_m] at hm
      exact ⟨fresh_safe hstep2 (by decide) hstep (.inr hl) (i := 0) (by decide), hm.2⟩

/-- **Messages sent before `B` are safe**, if `'Human'` does not send the message of the secret
    before `B`. -/
theorem msg_safe {es : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es)
    (hInf : ∀ (x : Nat), ¬ActionAt (build es) x (LAction.user (⟨"H", false, [pub "Human"]⟩ : DFact)))
    (hDev : ∀ (b b_1 b_2 : Bytes) (n n_1 : Nat),
      ActionAt (build es) n (LAction.user (⟨"Device", false, [b, b_2]⟩ : DFact)) →
      ActionAt (build es) n_1 (LAction.user (⟨"Device", false, [b_1, b_2]⟩ : DFact)) → b = b_1)
    {pre2 : List (Entry DFact DFact)} {σ2 : (Rule.model sig S_2.deep).Vars} {hs2 : List Nat}
    (hstep2 : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre2 (Rule.model sig S_2.deep) σ2 hs2)
    (hDev0 : ∃ i, ActionAt (build es) i (LAction.user (⟨"Device", false, [pub "Human", σ2 ⟨"D",
    .pub⟩]⟩ : DFact)))
    {B : Nat} (hno : ∀ b n, n < B → ¬ ActionAt (build es) n
      (LAction.user (⟨"Send", false, [pub "Human", b, appN sig "m" [σ2 ⟨"m", .fresh⟩]]⟩ : DFact))) :
    ∀ n m, n < B → es[n]? = some (.net m) → SafeS pre2.length m := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih => ?_
  intro m hn hm
  have hmsg : ∀ n' m', n' < n → es[n']? = some (.net m') → SafeS pre2.length m' :=
    fun n' m' h1 h2 => ih n' h1 m' (by omega) h2
  have hfi := fact_inv hes hInf hDev hstep2 hDev0 hmsg
  rcases net_origin hes hm with ⟨pre, s, hpfx, rfl, rfl⟩ | ⟨pre, r, σ, hs, o, ho, hstep, rfl, hpos⟩
  · exact Safe.rand DyLean.bytes_disjoint (secret_fresh hstep2 (by decide)) hpfx
  have hinv : ∀ q f, q < pre.length → es[q]? = some (.st (.user f)) → FInv pre2.length (σ2 ⟨"D", .pub⟩)
      (appN sig "m" [σ2 ⟨"m", .fresh⟩]) f :=
    fun q f hq hf => hfi q (by omega) f hf
  suffices hall : ∀ m ∈ r.outs σ (freshVec pre.length r.nFresh), SafeS pre2.length m from
    hall _ (List.getElem_mem ho)
  have hm := hstep.mem
  rule_cases hm
  all_goals try (unfold_rules; done)
  all_goals unfold_rules
  all_goals simp (config := {decide := true}) [safeS_pair, safeS_m, safeS_pub, safeS_code, safeS_pw]
  all_goals have hlen := hstep.checks.1
  all_goals unfold_rules at hlen
  all_goals rcases hs with _ | ⟨g_0, _ | ⟨g_1, _ | ⟨g_2, _ | ⟨g_3, _ | ⟨g_4, hs⟩⟩⟩⟩⟩
  all_goals try (simp at hlen; done)
  all_goals try (simp only [List.length_cons, List.length_nil] at hlen; omega)
  all_goals have hp := hstep.prem
  all_goals unfold_rules at hp
  -- H_send: a known value
  · obtain ⟨hlt, h0⟩ := hp
    have i0 := hinv _ _ hlt h0
    simp (config := {decide := true}) [FInv, safeS_pub] at i0
    exact ⟨pub_safe hstep (by decide) rfl _, i0⟩
  -- ChanOut_A: no rule concludes `Out_A`
  · obtain ⟨hlt, h0⟩ := hp
    obtain ⟨pre0, r0, σ0, hs0, c0, hc0, hstep0, hf0, -⟩ := fact_origin hes h0
    have hm0 := hstep0.mem
    rule_cases hm0
    all_goals (have hmem : _ ∈ _ := List.getElem_mem hc0; rw [hf0] at hmem)
    all_goals try (unfold_rules at hmem; done)
    all_goals unfold_rules at hmem
  -- H_1: what `Setup` gave `'Human'`
  · obtain ⟨hlt, h0⟩ := hp
    have i0 := hinv _ _ hlt h0
    simp (config := {decide := true}) [FInv, safeS_pair, safeS_m, safeS_pub, safeS_pw] at i0
    simp [i0]
  -- H_4: the secret only after `'Human'` sent the message (H_1)
  · obtain ⟨⟨hlt0, hAg⟩, hlt1, h1⟩ := hp
    have i1 := hinv _ _ hlt1 h1
    simp (config := {decide := true}) [FInv, safeS_pair, safeS_m, safeS_pub, safeS_code] at i1
    rcases i1 with h | ⟨hH, hx, hm⟩
    · exact ⟨pub_safe hstep (by decide) rfl _, h.1⟩
    exfalso
    obtain ⟨pre1, r1, σ1, hs1, c1, hc1, hstep1, hf1, hk1⟩ := fact_origin hes hAg
    have hm1 := hstep1.mem
    rule_cases hm1
    all_goals (have hmem : _ ∈ _ := List.getElem_mem hc1; rw [hf1] at hmem)
    all_goals try (unfold_rules at hmem; done)
    all_goals unfold_rules at hmem
    obtain ⟨hH1, -, -, -, -, hm1, -⟩ := hmem
    have hsend := act_of_step hstep1
      (a := ⟨"Send", false, [σ1 ⟨"H", .pub⟩, pub "m", appN sig "m" [σ1 ⟨"m", .fresh⟩]]⟩) (by unfold_rules)
    rw [← hH1, hH, ← hm1, hm] at hsend
    exact hno _ _ (by omega) hsend

/-- **`message_authentication`** of the derived DyLean model. -/
theorem message_authentication_model : DyLean.Holds message_authentication.deep := by
  simp only [DyLean.Holds, DSL.Holds, message_authentication.deep, AllTraces, Theory.formula]
  intro tr hreach hlin hres
  simp only [DyLean.theoryData, Theory.transition] at hreach
  have hd : Tamarin.TraceDisjoint DFact DFact := DyLean.trace_disjoint
  obtain ⟨es, rfl, hes⟩ := Tamarin.build_of_reachable hd hreach
  have hres' := hres
  simp only [Theory.restrictionsHold, DyLean.theoryData, deep, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp] at hres'
  obtain ⟨hInf, -, -, -, hDev⟩ := hres'
  simp (config := {decide := true}) [Theory.formula, Formula.dsl, only_infallible_humans.deep, Device.deep,
    updTime, updEnv, Term.ev] at hInf hDev
  simp (config := {decide := true}) [Formula.dsl, updTime, updEnv, Term.ev, DyLean.theoryData]
  intro S m k hact
  -- `Commit(S, 'Human', m)` is logged by `S_6`
  rw [actionAt_build hd] at hact
  obtain ⟨ri, hri, ha⟩ := hact
  obtain ⟨pre6, r6, σ6, hs6, hstep6, hpos6, rfl, hact6⟩ := user_action_origin hes hri ha
  have hm6 := hstep6.mem
  rule_cases hm6
  all_goals try (unfold_rules at hact6; done)
  unfold_rules at hact6
  have hlen6 := hstep6.checks.1
  unfold_rules at hlen6
  obtain ⟨g6_0, g6_1, rfl⟩ : ∃ g6_0 g6_1, hs6 = [g6_0, g6_1] := by
    match hs6, hlen6 with | [g6_0, g6_1], _ => exact ⟨g6_0, g6_1, rfl⟩
  have hp6 := hstep6.prem
  unfold_rules at hp6
  obtain ⟨⟨-, hAg6⟩, hlt6, hIn6⟩ := hp6
  -- `AgSt_S3` comes from `S_2`, whose fresh `~c` is the secret
  obtain ⟨pre2, r2, σ2, hs2, c2, hc2, hstep2, hf2, -⟩ := fact_origin hes hAg6
  have hm2 := hstep2.mem
  rule_cases hm2
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc2; rw [hf2] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨-, hH2, -, -, -, hmm2, hot2⟩ := hmem
  have hsec := hot2.trans (hstep2.fresh 0 (by decide))
  -- `S_2`'s `AgSt_S0` comes from `Setup`, which logged `Device('Human', D)`
  have hlen2 := hstep2.checks.1
  unfold_rules at hlen2
  obtain ⟨g2_0, g2_1, rfl⟩ : ∃ g2_0 g2_1, hs2 = [g2_0, g2_1] := by
    match hs2, hlen2 with | [g2_0, g2_1], _ => exact ⟨g2_0, g2_1, rfl⟩
  have hp2 := hstep2.prem
  unfold_rules at hp2
  obtain ⟨⟨-, hAgS0⟩, -, -⟩ := hp2
  obtain ⟨pre0, r0, σ0, hs0, c0, hc0, hstep0, hf0, -⟩ := fact_origin hes hAgS0
  have hm0 := hstep0.mem
  rule_cases hm0
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc0; rw [hf0] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨-, hH0, -, hD0, -⟩ := hmem
  have hDev0 : ∃ i, ActionAt (build es) i
      (LAction.user (⟨"Device", false, [pub "Human", σ2 ⟨"D", .pub⟩]⟩ : DFact)) := by
    have h := act_of_step hstep0 (a := ⟨"Device", false, [σ0 ⟨"H", .pub⟩, σ0 ⟨"D", .pub⟩]⟩) (by unfold_rules)
    rw [← hH0, ← hD0, ← hH2, ← hact6.2.1] at h
    exact ⟨_, h⟩
  -- otherwise every message sent before the `In` of `S_6` is safe, and so is `code(~c)`
  refine Classical.byContradiction fun hno => ?_
  have hno' : ∀ b n, n < g6_1 → ¬ ActionAt (build es) n
      (LAction.user (⟨"Send", false, [pub "Human", b, appN sig "m" [σ2 ⟨"m", .fresh⟩]]⟩ : DFact)) := by
    intro b n hn ha
    refine hno ⟨b, n, ?_, ?_⟩
    · rw [hact6.2.2, hmm2]; exact ha
    · have : (Rule.model sig S_6.deep).nFresh = 0 := by decide
      omega
  have hsafe := Safe.of_in DyLean.trace_disjoint attacker_exact DyLean.bytes_disjoint sig_builtin rfl hes
    (secret_fresh hstep2 (by decide)) hIn6 (fun n m hn h => msg_safe hes hInf hDev hstep2 hDev0 hno' n m hn h)
  simp only [safeS_pair, safeS_m, safeS_code, safeS_pw] at hsafe
  rw [hsec] at hsafe
  exact not_safeS _ hsafe.1

/-- **`message_authentication`**: the model's proof, carried over by `semantics_iff`. -/
theorem message_authentication_proof : message_authentication :=
  (DyLean.semantics_iff _ (by simp [DyLean.theoryData, deep]) (by decide +kernel)).2 message_authentication_model

end Google2Step_MA_infallible
