/- Proofs about `MPAuth_MA.spthy` read with `-D=infallible`
(`examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/AuthenticationProtocols/MPAuth_MA+infallible.spthy`).

Tamarin's proofs of the lemmas below hold of this configuration only: the file's proofs do not
give them (design decision D415). Each is proved in the DyLean model that `#tamarin_dylean`
derives from the configuration's theory, with Bob DyLean's method: `<lemma>_model` follows a
trace back through the rule instances that logged its actions and concluded their premises, and
uses the restrictions; `<lemma>_proof` carries it to Tamarin's semantics with the model's
`semantics_iff`, which `#tamarin_model_correspondence` proves for this theory. -/
import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.MPAuth_MA.Variants.infallible.Theory
import TamarinDyLean.DyLeanProof
import TamarinDyLean.Traces.Origin
import TamarinDyLean.ProtocolProofs.Secrecy

#tamarin_dylean MPAuth_MA_infallible.deep as MPAuth_MA_infallible.DyLean

namespace MPAuth_MA_infallible.DyLean
#tamarin_model_correspondence
end MPAuth_MA_infallible.DyLean

namespace MPAuth_MA_infallible
open Tamarin Tamarin.Semantics TamarinDyLean DY

/-- The rules' data, unfolded: premises, actions and conclusions of an instance as `DFact`s. -/
syntax "unfold_rules" (Lean.Parser.Tactic.location)? : tactic

set_option hygiene false in
macro_rules
  | `(tactic| unfold_rules $[$loc]?) => `(tactic| simp (config := {decide := true}) [Rule.model,
      H_fresh.deep, H_send.deep, H_receive.deep, H_send_S.deep, H_receive_S.deep, H_send_S2.deep,
      H_send_S3.deep, H_send_S4.deep, H_receive_S2.deep, H_receive_S4.deep, ChanOut_S.deep,
      ChanIn_S.deep, ChanOut_C.deep, ChanIn_C.deep, ChanIn_CAdv.deep, ChanOut_A.deep,
      ChanIn_A.deep, passworddistribution.deep, publickeyinfrastructure.deep, SetupAfterEA.deep,
      D_15.deep, D_17.deep, S_13.deep, S_19.deep, H_12.deep, H_16.deep, Rule.premE, Rule.factE,
      Prem.fact, Term.ev, Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?,
      List.findIdx?.go] $[$loc]?)

/-- The rule of a step: one of the theory's rules. -/
syntax "rule_cases" ident : tactic

set_option hygiene false in
macro_rules
  | `(tactic| rule_cases $h) => `(tactic| (simp only [deep, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at $h:ident; rcases $h:ident with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl))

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
  .merge (.merge (.merge (.merge (.merge .pairing .signing) .asymmetricEncryption) .hashing)
    .symmetricEncryption) (.of_nil rfl)

/-- The attacker of the model is the attacker of the signature. -/
theorem attacker_exact : Tamarin.AttackerExact sig := ⟨DyLean.attacker_iff, DyLean.base_iff⟩

/-- A fresh value is not an application. -/
theorem view_none_of_isFresh {b : Bytes} (h : isFresh b = true) : b.view? AppF = none := by
  cases hv : b.view? AppF with
  | none => rfl
  | some x => rw [eq_node_of_view hv] at h; simp [isFresh, DyLean.bytes_disjoint.rnd_node] at h

/-- The value of a public variable of a step is a public name. -/
theorem pub_of_step {es pre : List (Entry DFact DFact)} {ru : Tamarin.Semantics.Rule}
    {σ : (Rule.model sig ru).Vars} {hs : List Nat}
    (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre (Rule.model sig ru) σ hs)
    {v : Tamarin.Semantics.Var} (hv : v ∈ ru.varsS) (hpub : v.sort = .pub) : isPub (σ v) = true := by
  have hwf : ru.wf sig σ := hstep.wf
  have h := hwf.2 v hv
  rw [hpub] at h
  exact h

/-- The value of a fresh variable of a step is not an application. -/
theorem fresh_view {es pre : List (Entry DFact DFact)} {ru : Tamarin.Semantics.Rule}
    {σ : (Rule.model sig ru).Vars} {hs : List Nat}
    (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre (Rule.model sig ru) σ hs)
    {v : Tamarin.Semantics.Var} (hv : v ∈ ru.varsS) (hfr : v.sort = .fresh) : (σ v).view? AppF = none := by
  have hwf : ru.wf sig σ := hstep.wf
  have h := hwf.2 v hv
  rw [hfr] at h
  exact view_none_of_isFresh h

/-- An action of a step is logged at the step's event. -/
theorem act_of_step {es pre : List (Entry DFact DFact)} {r : Tamarin.Rule DFact DFact} {σ : r.Vars}
    {hs : List Nat} (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre r σ hs)
    {a : DFact} (ha : a ∈ r.actions σ (freshVec pre.length r.nFresh)) :
    ActionAt (build es) (pre.length + r.nFresh) (LAction.user a) :=
  (actionAt_build DyLean.trace_disjoint es _ _).2 ⟨_, hstep.event, by
    simp only [Rule.instAt, mkInstance, List.mem_map, LAction.user.injEq]; exact ⟨a, ha, rfl⟩⟩

/-- A pair is not a public name. -/
theorem pair_not_pub {a b : Bytes} : isPub (appN sig "pair" [a, b]) = false := by
  rw [appN_of_freeSymN sig (f := "pair") (by decide)]
  simp [isPub, DyLean.bytes_disjoint.lit_node]

/-! ### Where the states come from -/

/-- The state of an `S_13` step comes from a `SetupAfterEA` step, for the same human: its `~rS` and
    `~rD`. -/
theorem s13_setup {es pre : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es)
    {σ : (Rule.model sig S_13.deep).Vars} {hs : List Nat}
    (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre (Rule.model sig S_13.deep) σ hs) :
    ∃ (pre0 : List (Entry DFact DFact)) (σ0 : (Rule.model sig SetupAfterEA.deep).Vars) (hs0 : List Nat),
      StepAt (List.map (Rule.model deep.sig) deep.rules) es pre0
        (Rule.model sig SetupAfterEA.deep) σ0 hs0 ∧ σ0 ⟨"H", .pub⟩ = σ ⟨"H", .pub⟩ ∧
      σ ⟨"rS", .fresh⟩ = freshValue (pre0.length + 1) 32 ∧
      σ ⟨"rD", .fresh⟩ = freshValue (pre0.length + 2) 32 := by
  have hlen := hstep.checks.1
  unfold_rules at hlen
  obtain ⟨g0, g1, rfl⟩ : ∃ g0 g1, hs = [g0, g1] := by
    match hs, hlen with | [g0, g1], _ => exact ⟨g0, g1, rfl⟩
  have hp := hstep.prem
  unfold_rules at hp
  obtain ⟨⟨-, hAg⟩, -⟩ := hp
  obtain ⟨pre0, r0, σ0, hs0, c0, hc0, hstep0, hf0, -⟩ := fact_origin hes hAg
  have hm0 := hstep0.mem
  rule_cases hm0
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc0; rw [hf0] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨-, -, -, hH, -, hrS, hrD⟩ := hmem
  exact ⟨pre0, σ0, hs0, hstep0, hH.symm, hrS.trans (hstep0.fresh 1 (by decide)),
    hrD.trans (hstep0.fresh 2 (by decide))⟩

/-- The state of a `D_15` step comes from an earlier `SetupAfterEA` step, for the same human and
    device: its `~rS` and `~rD`. -/
theorem d15_setup {es pre : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es)
    {σ : (Rule.model sig D_15.deep).Vars} {hs : List Nat}
    (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre (Rule.model sig D_15.deep) σ hs) :
    ∃ (pre0 : List (Entry DFact DFact)) (σ0 : (Rule.model sig SetupAfterEA.deep).Vars) (hs0 : List Nat),
      StepAt (List.map (Rule.model deep.sig) deep.rules) es pre0
        (Rule.model sig SetupAfterEA.deep) σ0 hs0 ∧ σ0 ⟨"H", .pub⟩ = σ ⟨"H", .pub⟩ ∧
      σ0 ⟨"D", .pub⟩ = σ ⟨"D", .pub⟩ ∧
      σ ⟨"rS", .fresh⟩ = freshValue (pre0.length + 1) 32 ∧
      σ ⟨"rD", .fresh⟩ = freshValue (pre0.length + 2) 32 ∧
      pre0.length + (Rule.model sig SetupAfterEA.deep).nFresh < pre.length := by
  have hlen := hstep.checks.1
  unfold_rules at hlen
  obtain ⟨g0, g1, rfl⟩ : ∃ g0 g1, hs = [g0, g1] := by
    match hs, hlen with | [g0, g1], _ => exact ⟨g0, g1, rfl⟩
  have hp := hstep.prem
  unfold_rules at hp
  obtain ⟨⟨hlt0, hAg⟩, -⟩ := hp
  obtain ⟨pre0, r0, σ0, hs0, c0, hc0, hstep0, hf0, hk0⟩ := fact_origin hes hAg
  have hm0 := hstep0.mem
  rule_cases hm0
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc0; rw [hf0] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨hD, hH, -, -, -, -, hrS, hrD⟩ := hmem
  exact ⟨pre0, σ0, hs0, hstep0, hH.symm, hD.symm, hrS.trans (hstep0.fresh 1 (by decide)),
    hrD.trans (hstep0.fresh 2 (by decide)), by omega⟩

/-- The state of a `D_17` step comes from an earlier `D_15` step, whose state comes from a
    `SetupAfterEA` step; the `D_15` step received the server's encryption before. -/
theorem d17_chain {es pre : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es)
    {σ : (Rule.model sig D_17.deep).Vars} {hs : List Nat}
    (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre (Rule.model sig D_17.deep) σ hs) :
    ∃ (pre15 : List (Entry DFact DFact)) (σ15 : (Rule.model sig D_15.deep).Vars) (hs15 : List Nat)
      (pre0 : List (Entry DFact DFact)) (σ0 : (Rule.model sig SetupAfterEA.deep).Vars) (hs0 : List Nat)
          (q : Nat),
      StepAt (List.map (Rule.model deep.sig) deep.rules) es pre15 (Rule.model sig D_15.deep) σ15 hs15 ∧
      StepAt (List.map (Rule.model deep.sig) deep.rules) es pre0 (Rule.model sig SetupAfterEA.deep) σ0 hs0 ∧
      σ15 ⟨"H", .pub⟩ = σ ⟨"H", .pub⟩ ∧ σ15 ⟨"D", .pub⟩ = σ ⟨"D", .pub⟩ ∧
      σ15 ⟨"m", .fresh⟩ = σ ⟨"m", .fresh⟩ ∧ σ0 ⟨"H", .pub⟩ = σ ⟨"H", .pub⟩ ∧ σ0 ⟨"D", .pub⟩ = σ ⟨"D", .pub⟩ ∧
      σ ⟨"rS", .fresh⟩ = freshValue (pre0.length + 1) 32 ∧
      σ ⟨"rD", .fresh⟩ = freshValue (pre0.length + 2) 32 ∧ q < pre.length ∧
      es[q]? = some (.st (.In (appN sig "senc" [appN sig "pair" [appN sig "m" [σ ⟨"m", .fresh⟩],
        σ ⟨"rS2", .fresh⟩], appN sig "f" [appN sig "pair" [σ ⟨"rS", .fresh⟩, σ ⟨"rD", .fresh⟩]]]))) ∧
      pre0.length + (Rule.model sig SetupAfterEA.deep).nFresh < pre15.length ∧ pre15.length < pre.length := by
  have hlen := hstep.checks.1
  unfold_rules at hlen
  obtain ⟨g0, g1, rfl⟩ : ∃ g0 g1, hs = [g0, g1] := by
    match hs, hlen with | [g0, g1], _ => exact ⟨g0, g1, rfl⟩
  have hp := hstep.prem
  unfold_rules at hp
  obtain ⟨⟨hlt0, hAg⟩, -⟩ := hp
  obtain ⟨pre15, r15, σ15, hs15, c15, hc15, hstep15, hf15, hk15⟩ := fact_origin hes hAg
  have hm15 := hstep15.mem
  rule_cases hm15
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc15; rw [hf15] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨hD, hH, -, -, -, -, hrS, hrD, hm, hrS2⟩ := hmem
  obtain ⟨pre0, σ0, hs0, hstep0, hH0, hD0, hrS0, hrD0, hlt00⟩ := d15_setup hes hstep15
  have hlen15 := hstep15.checks.1
  unfold_rules at hlen15
  obtain ⟨g15_0, g15_1, rfl⟩ : ∃ g15_0 g15_1, hs15 = [g15_0, g15_1] := by
    match hs15, hlen15 with | [g15_0, g15_1], _ => exact ⟨g15_0, g15_1, rfl⟩
  have hp15 := hstep15.prem
  unfold_rules at hp15
  obtain ⟨-, hlt15, hIn15⟩ := hp15
  have h0 : (Rule.model sig D_15.deep).nFresh = 0 := by decide
  refine ⟨pre15, σ15, [g15_0, g15_1], pre0, σ0, hs0, g15_1, hstep15, hstep0, hH.symm, hD.symm, hm.symm,
    hH0.trans hH.symm, hD0.trans hD.symm, hrS.trans hrS0, hrD.trans hrD0, by omega, ?_, hlt00, by omega⟩
  rw [hm, hrS2, hrS, hrD]
  exact hIn15

/-- The state of an `H_12` step comes from a `SetupAfterEA` step, for the same human: its `~m`. -/
theorem h12_setup {es pre : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es)
    {σ : (Rule.model sig H_12.deep).Vars} {hs : List Nat}
    (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre (Rule.model sig H_12.deep) σ hs) :
    ∃ (pre0 : List (Entry DFact DFact)) (σ0 : (Rule.model sig SetupAfterEA.deep).Vars) (hs0 : List Nat),
      StepAt (List.map (Rule.model deep.sig) deep.rules) es pre0 (Rule.model sig SetupAfterEA.deep) σ0 hs0 ∧
      σ ⟨"m", .fresh⟩ = freshValue (pre0.length + 0) 32 := by
  have hlen := hstep.checks.1
  unfold_rules at hlen
  obtain ⟨g0, rfl⟩ : ∃ g0, hs = [g0] := by
    match hs, hlen with | [g0], _ => exact ⟨g0, rfl⟩
  have hp := hstep.prem
  unfold_rules at hp
  obtain ⟨-, hAg⟩ := hp
  obtain ⟨pre0, r0, σ0, hs0, c0, hc0, hstep0, hf0, -⟩ := fact_origin hes hAg
  have hm0 := hstep0.mem
  rule_cases hm0
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc0; rw [hf0] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨-, -, -, -, hm, -, -⟩ := hmem
  exact ⟨pre0, σ0, hs0, hstep0, hm.trans (hstep0.fresh 0 (by decide))⟩

/-- A secure-channel input was a secure-channel output before. -/
theorem in_s_out_s {es : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es) {g : Nat} {a b xn x : Bytes}
    (hg : es[g]? = some (.st (.user (⟨"In_S", false, [a, b, xn, x]⟩ : DFact)))) :
    ∃ g', g' < g ∧ es[g']? = some (.st (.user (⟨"Out_S", false, [a, b, xn, x]⟩ : DFact))) := by
  obtain ⟨pre1, r1, σ1, hs1, c1, hc1, hstep1, hf1, hk1⟩ := fact_origin hes hg
  have hm1 := hstep1.mem
  rule_cases hm1
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc1; rw [hf1] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hmem
  have hlen := hstep1.checks.1
  unfold_rules at hlen
  obtain ⟨g1, rfl⟩ : ∃ g1, hs1 = [g1] := by
    match hs1, hlen with | [g1], _ => exact ⟨g1, rfl⟩
  have hp := hstep1.prem
  unfold_rules at hp
  obtain ⟨hlt, hSec⟩ := hp
  obtain ⟨pre2, r2, σ2, hs2, c2, hc2, hstep2, hf2, hk2⟩ := fact_origin hes hSec
  have hm2 := hstep2.mem
  rule_cases hm2
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc2; rw [hf2] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨ha2, hb2, hxn2, hx2⟩ := hmem
  have hlen2 := hstep2.checks.1
  unfold_rules at hlen2
  obtain ⟨g2, rfl⟩ : ∃ g2, hs2 = [g2] := by
    match hs2, hlen2 with | [g2], _ => exact ⟨g2, rfl⟩
  have hp2 := hstep2.prem
  unfold_rules at hp2
  obtain ⟨hlt2, hOut⟩ := hp2
  refine ⟨g2, by omega, ?_⟩
  rw [ha2, hb2, hxn2, hx2]
  exact hOut

/-! ### The device's `m` came from `'Human'`

  A `D_17` step of `'Human'` waits for `'ok'` from `'Human'` on the secure channel; only `H_16` sends
  it (`'Human'` is infallible), after receiving `m(~m)` from a `D_15` step of the device, and after
  sending that `m(~m)` (`H_12`). The device processes one message at a time (`DeviceProcessing`): that
  `D_15` step is the one of the `D_17` step. -/

/-- **A `D_17` step of `'Human'` is for a message that `'Human'` sent before.** -/
theorem d17_send {es : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es)
    (hInf : ∀ (x : Nat), ¬ActionAt (build es) x (LAction.user (⟨"H", false, [pub "Human"]⟩ : DFact)))
    (hSIK : ∀ (b : Bytes) (n : Nat), ActionAt (build es) n (LAction.user (⟨"H", false, [b]⟩ : DFact)) →
      ∃ n_1, ActionAt (build es) n_1 (LAction.user (⟨"Setup", false, [b]⟩ : DFact)) ∧ n_1 < n)
    (hNSR : ∀ (b b_1 b_2 b_3 b_4 b_5 b_6 b_7 : Bytes) (n n_1 : Nat),
      ActionAt (build es) n (LAction.user (⟨"Roles", false, [b, b_2, b_4, b_6]⟩ : DFact)) →
      ActionAt (build es) n_1 (LAction.user (⟨"Roles", false, [b_1, b_3, b_5, b_7]⟩ : DFact)) →
        ¬b = b_2 ∧ ¬b = b_3 ∧ ¬b = b_4 ∧ ¬b = b_5 ∧ ¬b = b_6 ∧ ¬b = b_7 ∧ ¬b_2 = b_4 ∧ ¬b_2 = b_5 ∧
          ¬b_2 = b_6 ∧ ¬b_2 = b_7 ∧ ¬b_4 = b_6 ∧ ¬b_4 = b_7)
    (hDP : ∀ (b b_1 b_2 b_3 : Bytes) (n n_1 n_2 n_3 : Nat),
      ActionAt (build es) n (LAction.user (⟨"Device", false, [b_1, b]⟩ : DFact)) →
      ActionAt (build es) n_1 (LAction.user (⟨"D", false, [b]⟩ : DFact)) →
      ActionAt (build es) n_2 (LAction.user (⟨"D", false, [b]⟩ : DFact)) →
      ActionAt (build es) n_3 (LAction.user (⟨"DfromHx", false, [b, b_1, b_2, b_3]⟩ : DFact)) →
      n < n_1 → n_1 < n_3 → n < n_2 → n_2 < n_3 → n_1 = n_2)
    {pre : List (Entry DFact DFact)} {σ : (Rule.model sig D_17.deep).Vars} {hs : List Nat}
    (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre (Rule.model sig D_17.deep) σ hs)
    (hH : σ ⟨"H", .pub⟩ = pub "Human") :
    ∃ n, n < pre.length ∧ ActionAt (build es) n
      (LAction.user (⟨"Send", false, [pub "Human", pub "m", appN sig "m" [σ ⟨"m", .fresh⟩]]⟩ : DFact)) := by
  have hlen := hstep.checks.1
  unfold_rules at hlen
  obtain ⟨g0, g1, rfl⟩ : ∃ g0 g1, hs = [g0, g1] := by
    match hs, hlen with | [g0, g1], _ => exact ⟨g0, g1, rfl⟩
  have hp := hstep.prem
  unfold_rules at hp
  obtain ⟨-, hlt1, hInS⟩ := hp
  -- the state: from a `D_15` step of the device, whose state is from a `SetupAfterEA` step
  obtain ⟨pre15, σ15, hs15, pre0, σ0, hs0, -, hstep15, hstep0, hH15, hD15, hm15, hH0, hD0, -, -, -, -,
    hlt00, hlt15⟩ := d17_chain hes hstep
  -- the confirmation `'ok'` of `'Human'`: `Out_S('Human', D, 'ok', 'ok')`, by `H_16`
  rw [hH] at hInS
  obtain ⟨gA, hgA, hOutA⟩ := in_s_out_s hes hInS
  obtain ⟨preC, rC, σC, hsC, cC, hcC, hstepC, hfC, hkC⟩ := fact_origin hes hOutA
  have hmC := hstepC.mem
  rule_cases hmC
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hcC; rw [hfC] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  · -- H_send_S: an action `H('Human')`
    obtain ⟨hHC, -⟩ := hmem
    have ha := act_of_step hstepC (a := ⟨"H", false, [σC ⟨"H", .pub⟩]⟩) (by unfold_rules)
    rw [← hHC] at ha
    exact absurd ha (hInf _)
  -- H_16 of `'Human'` for the device: it sent `m(~m)` (`H_12`) and received it from the device
  obtain ⟨hHC, hDC⟩ := hmem
  have hlenC := hstepC.checks.1
  unfold_rules at hlenC
  obtain ⟨gC0, gC1, rfl⟩ : ∃ gC0 gC1, hsC = [gC0, gC1] := by
    match hsC, hlenC with | [gC0, gC1], _ => exact ⟨gC0, gC1, rfl⟩
  have hpC := hstepC.prem
  unfold_rules at hpC
  obtain ⟨⟨hltC0, hAgC⟩, hltC1, hInC⟩ := hpC
  -- `AgSt_H12` comes from `H_12`, which sent `m(~m)`
  obtain ⟨preE, rE, σE, hsE, cE, hcE, hstepE, hfE, hkE⟩ := fact_origin hes hAgC
  have hmE := hstepE.mem
  rule_cases hmE
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hcE; rw [hfE] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨hHE, -, -, -, hmE', -, -⟩ := hmem
  have hsend := act_of_step hstepE
    (a := ⟨"Send", false, [σE ⟨"H", .pub⟩, pub "m", appN sig "m" [σE ⟨"m", .fresh⟩]]⟩) (by unfold_rules)
  -- the device's `m(~m)` to `'Human'`: `Out_S(D, 'Human', 'm', m(~m))`, by a `D_15` step
  obtain ⟨gB, hgB, hOutB⟩ := in_s_out_s hes hInC
  obtain ⟨preY, rY, σY, hsY, cY, hcY, hstepY, hfY, hkY⟩ := fact_origin hes hOutB
  have hmY := hstepY.mem
  rule_cases hmY
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hcY; rw [hfY] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  · -- H_send_S by the device: a human, so it had a `Setup`, whose roles clash with the device's
    obtain ⟨hHY, -⟩ := hmem
    have ha := act_of_step hstepY (a := ⟨"H", false, [σY ⟨"H", .pub⟩]⟩) (by unfold_rules)
    obtain ⟨n1, hset, -⟩ := hSIK _ _ ha
    rw [actionAt_build DyLean.trace_disjoint] at hset
    obtain ⟨ri1, hri1, ha1⟩ := hset
    obtain ⟨pre1, r1, σ1, hs1, hstep1, -, rfl, hact1⟩ := user_action_origin hes hri1 ha1
    have hm1 := hstep1.mem
    rule_cases hm1
    all_goals try (unfold_rules at hact1; done)
    unfold_rules at hact1
    have hR1 := act_of_step hstep1 (a := ⟨"Roles", false, [σ1 ⟨"H", .pub⟩, σ1 ⟨"D", .pub⟩, σ1 ⟨"P", .pub⟩,
      σ1 ⟨"S", .pub⟩]⟩) (by unfold_rules)
    have hR0 := act_of_step hstep0 (a := ⟨"Roles", false, [σ0 ⟨"H", .pub⟩, σ0 ⟨"D", .pub⟩, σ0 ⟨"P", .pub⟩,
      σ0 ⟨"S", .pub⟩]⟩) (by unfold_rules)
    exact ((hNSR _ _ _ _ _ _ _ _ _ _ hR1 hR0).2.1 (by rw [← hact1, ← hHY, ← hDC, hD0])).elim
  obtain ⟨hDY, hHY, hmY'⟩ := hmem
  obtain ⟨pre0Y, σ0Y, hs0Y, hstep0Y, hH0Y, hD0Y, -, -, hlt0Y⟩ := d15_setup hes hstepY
  -- one message at a time: the two `D_15` steps are one
  have hDev0 := act_of_step hstep0 (a := ⟨"Device", false, [σ0 ⟨"H", .pub⟩, σ0 ⟨"D", .pub⟩]⟩)
    (by unfold_rules)
  have hDev0Y := act_of_step hstep0Y (a := ⟨"Device", false, [σ0Y ⟨"H", .pub⟩, σ0Y ⟨"D", .pub⟩]⟩)
    (by unfold_rules)
  have hD1 := act_of_step hstep15 (a := ⟨"D", false, [σ15 ⟨"D", .pub⟩]⟩) (by unfold_rules)
  have hD2 := act_of_step hstepY (a := ⟨"D", false, [σY ⟨"D", .pub⟩]⟩) (by unfold_rules)
  have hfin := act_of_step hstep (a := ⟨"DfromHx", false, [σ ⟨"D", .pub⟩, σ ⟨"H", .pub⟩, pub "ok", pub "ok"]⟩)
    (by unfold_rules)
  rw [hH0, hD0, hH] at hDev0
  rw [hH0Y, hD0Y, ← hHY, ← hDY, ← hHC, ← hDC] at hDev0Y
  rw [hD15] at hD1
  rw [← hDY, ← hDC] at hD2
  rw [hH] at hfin
  have hY : (Rule.model sig D_15.deep).nFresh = 0 := by decide
  have hlen1 : pre15.length = preY.length := by
    by_cases h01 : pre0.length ≤ pre0Y.length
    · have := hDP _ _ _ _ _ _ _ _ hDev0 hD1 hD2 hfin (by omega) (by omega) (by omega) (by omega)
      omega
    · have := hDP _ _ _ _ _ _ _ _ hDev0Y hD1 hD2 hfin (by omega) (by omega) (by omega) (by omega)
      omega
  have he := hstep15.conc_eq hstepY hlen1 1 (by unfold_rules) (by unfold_rules)
  unfold_rules at he
  obtain ⟨-, -, hmm⟩ := he
  refine ⟨preE.length + (Rule.model sig H_12.deep).nFresh, by omega, ?_⟩
  rw [hHC, hHE, ← hm15, hmm, ← hmY', hmE']
  exact hsend

/-! ### A secrecy kit for a compound key

  The library's `Safe.app_sig`, `knows_safe` and `Safe.of_in` ask the secrets to be random values.
  The key of this protocol is compound, `f(<~rS, ~rD>)`; the same arguments go through if no secret
  is safe and no literal is a secret. -/

/-- A secret that is not an application is not safe. -/
theorem not_safe_atom {Sec Prot : Bytes → Prop} {b : Bytes} (hv : b.view? AppF = none) (hs : Sec b) :
    ¬ Safe Sec Prot b := by
  intro h
  cases h with
  | atom _ _ hn => exact hn hs
  | app f args _ => rw [node_view] at hv; cases hv
  | hidden f args _ => rw [node_view] at hv; cases hv
  | senc m k _ _ => rw [node_view] at hv; cases hv
  | aenc m k _ _ => rw [node_view] at hv; cases hv
  | revealSign m k _ => rw [node_view] at hv; cases hv

/-- **Applying a function symbol to safe values gives a safe value**, if no secret is safe
    (`Safe.app_sig`, for secrets that need not be random values). -/
theorem app_sigK {Sec Prot : Bytes → Prop} {sg : Signature} (hrules : BuiltinOnly sg)
    (hms : sg.multiset = false) (hSecK : ∀ b, Sec b → ¬ Safe Sec Prot b)
    (f : String) (args : List Bytes) (h : ∀ a ∈ args, Safe Sec Prot a) :
    Safe Sec Prot (Tamarin.app sg f args) := by
  unfold Tamarin.app
  simp only [hms, hrules.noDH, hrules.noXor, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  cases hfs : sg.rules.findSome? (fun r => r.rewrite? f args) with
  | none => simp only [Signature.acSym?, hrules.noAC, List.find?_nil]; exact .app f args h
  | some b =>
    simp only
    obtain ⟨r, hr, hrw⟩ := List.exists_of_findSome?_eq_some hfs
    rcases mem_builtinRules (hrules.rules r hr) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- `fst(pair(x, y)) = x`
      obtain ⟨x, y, rfl, hb⟩ := rewrite_proj (.inl rfl) hrw
      rcases (h (node "pair" [x, y]) (by simp)).node_inv rfl with hargs | hf | ⟨hf, -⟩ | ⟨hf, -⟩ | ⟨hf, -⟩
      · rcases hb with rfl | rfl <;> exact hargs _ (by simp)
      all_goals simp at hf
    · -- `snd(pair(x, y)) = y`
      obtain ⟨x, y, rfl, hb⟩ := rewrite_proj (.inr rfl) hrw
      rcases (h (node "pair" [x, y]) (by simp)).node_inv rfl with hargs | hf | ⟨hf, -⟩ | ⟨hf, -⟩ | ⟨hf, -⟩
      · rcases hb with rfl | rfl <;> exact hargs _ (by simp)
      all_goals simp at hf
    · -- `sdec(senc(m, k), k) = m`: a protected encryption needs its secret key
      obtain ⟨m, k, rfl, hb⟩ := rewrite_sdec hrw
      rw [hb]
      rcases (h (node "senc" [m, k]) (by simp)).node_inv rfl with
        hargs | hf | ⟨-, m', k', he, hk, -⟩ | ⟨hf, -⟩ | ⟨hf, -⟩
      · exact hargs _ (by simp)
      · simp at hf
      · simp only [List.cons.injEq, and_true] at he
        rw [← he.2] at hk
        exact (hSecK k hk (h k (by simp))).elim
      all_goals simp at hf
    · -- `adec(aenc(m, pk(k)), k) = m`: likewise
      obtain ⟨m, k, rfl, hb⟩ := rewrite_adec hrw
      rw [hb]
      rcases (h (node "aenc" [m, node "pk" [k]]) (by simp)).node_inv rfl with
        hargs | hf | ⟨hf, -⟩ | ⟨-, m', k', he, hk, -⟩ | ⟨hf, -⟩
      · exact hargs _ (by simp)
      · simp at hf
      · simp at hf
      · simp only [List.cons.injEq, and_true] at he
        have hk' := (node_inj he.2).2
        simp only [List.cons.injEq, and_true] at hk'
        rw [← hk'] at hk
        exact (hSecK k hk (h k (by simp))).elim
      · simp at hf
    · -- `verify(…) = true`
      rw [rewrite_true hrw]; exact .app _ _ (by simp)
    · -- `revealVerify(…) = true`
      rw [rewrite_true hrw]; exact .app _ _ (by simp)
    · -- `getMessage(revealSign(m, k)) = m`
      obtain ⟨m, k, rfl, hb⟩ := rewrite_getMessage hrw
      rw [hb]
      rcases (h (node "revealSign" [m, k]) (by simp)).node_inv rfl with
        hargs | hf | ⟨hf, -⟩ | ⟨hf, -⟩ | ⟨-, m', k', he, hm⟩
      · exact hargs _ (by simp)
      · simp at hf
      · simp at hf
      · simp at hf
      · simp only [List.cons.injEq, and_true] at he
        rw [he.1]; exact hm

/-- **The attacker knows only safe values**, if everything sent is safe, no secret is safe and no
    literal is a secret (`knows_safe`). -/
theorem knows_safeK {Sec Prot : Bytes → Prop} (hSecK : ∀ b, Sec b → ¬ Safe Sec Prot b)
    (hlit : ∀ l, ¬ Sec (Literal.literalToBytes l)) {es : List (Entry DFact DFact)}
    (hsent : ∀ (i : Nat) (m : Bytes), es[i]? = some (.net m) → Safe Sec Prot m) :
    ∀ b, KnowsE sig es b → Safe Sec Prot b := by
  intro b hk
  induction hk with
  | sent hi => exact hsent _ _ hi
  | lit l => exact .atom _ (DyLean.bytes_disjoint.app_lit l) (hlit l)
  | app f args _ _ ih => exact app_sigK sig_builtin rfl hSecK f args ih
  | elem hm => rw [show sig.multiset = false from rfl] at hm; cases hm
  | acElem hs => rw [sig_builtin.noAC] at hs; cases hs

/-- **What an honest party received is safe**, if everything sent before is safe, no secret is
    safe and no literal is a secret (`Safe.of_in`). -/
theorem of_inK {Sec Prot : Bytes → Prop} (hSecK : ∀ b, Sec b → ¬ Safe Sec Prot b)
    (hlit : ∀ l, ¬ Sec (Literal.literalToBytes l)) {es : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es) {h : Nat} {x : Bytes}
    (hh : es[h]? = some (.st (.In x)))
    (hsent : ∀ (n : Nat) (m : Bytes), n < h → es[n]? = some (.net m) → Safe Sec Prot m) :
    Safe Sec Prot x := by
  obtain ⟨pre, hpfx, rfl, hk, -⟩ := in_origin hes hh
  have hK := (attackerKnows_buildE DyLean.trace_disjoint attacker_exact pre _).1 hk
  exact knows_safeK hSecK hlit (es := pre) (fun n m hn => by
    have hnl := (List.getElem?_eq_some_iff.1 hn).1
    refine hsent n m (by omega) ?_
    rw [getElem?_of_prefix hpfx (by simp; omega), List.getElem?_append_left hnl]; exact hn) _ hK

/-! ### The key of a `SetupAfterEA` step -/

/-- The key of the `SetupAfterEA` step at `t0`: `f(<~rS, ~rD>)`. -/
def keyK (t0 : Nat) : Bytes := node "f" [node "pair" [freshValue (t0 + 1) 32, freshValue (t0 + 2) 32]]

/-- The secrets of the `SetupAfterEA` step at `t0`: `~rS`, `~rD` and the key. -/
def SecK (t0 : Nat) (b : Bytes) : Prop :=
  b = freshValue (t0 + 1) 32 ∨ b = freshValue (t0 + 2) 32 ∨ b = keyK t0

/-- The encryptions under the key: the server's `senc(<m(y), r2>, k)` (`S_13`), and the device's
    `senc(f(<m(y), r2>), k)` (`D_17`) for an `m(y)` that `'Human'` sent before `B`, for random values
    `y` and `r2` that are no secrets. -/
def ProtK (es : List (Entry DFact DFact)) (t0 B : Nat) (b : Bytes) : Prop :=
  ∃ y r2, y.view? AppF = none ∧ ¬ SecK t0 y ∧ r2.view? AppF = none ∧ ¬ SecK t0 r2 ∧
    (b = node "senc" [node "pair" [node "m" [y], r2], keyK t0] ∨
      (b = node "senc" [node "f" [node "pair" [node "m" [y], r2]], keyK t0] ∧
        ∃ n, n < B ∧ ActionAt (build es) n
          (LAction.user (⟨"Send", false, [pub "Human", pub "m", appN sig "m" [y]]⟩ : DFact))))

/-- Values that reveal no secret of the `SetupAfterEA` step at `t0`. -/
abbrev SafeK (es : List (Entry DFact DFact)) (t0 B : Nat) : Bytes → Prop := Safe (SecK t0) (ProtK es t0 B)

theorem secK_not_safe {es : List (Entry DFact DFact)} {t0 B : Nat} : ∀ b, SecK t0 b → ¬ SafeK es t0 B b := by
  rintro b (rfl | rfl | rfl)
  · exact not_safe_atom (DyLean.bytes_disjoint.app_rnd _ _) (.inl rfl)
  · exact not_safe_atom (DyLean.bytes_disjoint.app_rnd _ _) (.inr (.inl rfl))
  · intro h
    rcases h.node_inv (f := "f") (args := [node "pair" [freshValue (t0 + 1) 32,
        freshValue (t0 + 2) 32]]) rfl with
      hargs | hf | ⟨hf, -⟩ | ⟨hf, -⟩ | ⟨hf, -⟩
    · exact not_safe_atom (DyLean.bytes_disjoint.app_rnd _ _) (.inl rfl)
        (Safe.pair (hargs (node "pair" [freshValue (t0 + 1) 32, freshValue (t0 + 2) 32]) (by simp))).1
    all_goals simp at hf

theorem secK_lit {t0 : Nat} (l : ByteArray) : ¬ SecK t0 (Literal.literalToBytes l) := by
  rintro (h | h | h)
  · have := congrArg (fun b => (Literal.bytesToLiteral b : Option ByteArray)) h
    simp [Literal.bytesToLiteral_literalToBytes, DyLean.bytes_disjoint.lit_rnd] at this
  · have := congrArg (fun b => (Literal.bytesToLiteral b : Option ByteArray)) h
    simp [Literal.bytesToLiteral_literalToBytes, DyLean.bytes_disjoint.lit_rnd] at this
  · have := congrArg (fun b => (Literal.bytesToLiteral b : Option ByteArray)) h
    simp [keyK, Literal.bytesToLiteral_literalToBytes, DyLean.bytes_disjoint.lit_node] at this

theorem safeK_pub {es : List (Entry DFact DFact)} {B : Nat} (t0 : Nat) (a : String) : SafeK es t0 B (pub a) :=
  .atom _ (DyLean.bytes_disjoint.app_lit _) (secK_lit _)

theorem safeK_pair {es : List (Entry DFact DFact)} {t0 B : Nat} {a b : Bytes} :
    SafeK es t0 B (appN sig "pair" [a, b]) ↔ SafeK es t0 B a ∧ SafeK es t0 B b := by
  rw [appN_of_freeSymN sig (f := "pair") (by decide)]
  exact ⟨Safe.pair, fun ⟨ha, hb⟩ => Safe.node2 _ ha hb⟩

theorem safeK_m {es : List (Entry DFact DFact)} {t0 B : Nat} {a : Bytes} :
    SafeK es t0 B (appN sig "m" [a]) ↔ SafeK es t0 B a := by
  rw [appN_of_freeSymN sig (f := "m") (by decide)]
  refine ⟨fun h => ?_, fun h => .app _ _ (by simpa using h)⟩
  rcases h.node_inv rfl with hargs | hf | ⟨hf, -⟩ | ⟨hf, -⟩ | ⟨hf, -⟩
  · exact hargs _ (by simp)
  all_goals simp at hf

theorem safeK_f {es : List (Entry DFact DFact)} {t0 B : Nat} {a : Bytes} :
    SafeK es t0 B (appN sig "f" [a]) ↔ SafeK es t0 B a := by
  rw [appN_of_freeSymN sig (f := "f") (by decide)]
  refine ⟨fun h => ?_, fun h => .app _ _ (by simpa using h)⟩
  rcases h.node_inv rfl with hargs | hf | ⟨hf, -⟩ | ⟨hf, -⟩ | ⟨hf, -⟩
  · exact hargs _ (by simp)
  all_goals simp at hf

theorem safeK_pk {es : List (Entry DFact DFact)} {t0 B : Nat} {a : Bytes} :
    SafeK es t0 B (appN sig "pk" [a]) ↔ True := by
  rw [appN_of_freeSymN sig (f := "pk") (by decide)]
  exact ⟨fun _ => trivial, fun _ => .hidden _ _ (by simp)⟩

theorem safeK_senc_of {es : List (Entry DFact DFact)} {t0 B : Nat} {a b : Bytes} (ha : SafeK es t0 B a)
    (hb : SafeK es t0 B b) : SafeK es t0 B (appN sig "senc" [a, b]) := by
  rw [appN_of_freeSymN sig (f := "senc") (by decide)]
  exact Safe.node2 _ ha hb

theorem not_secK_of_safe {es : List (Entry DFact DFact)} {t0 B : Nat} {y : Bytes} (hv : y.view? AppF = none)
    (h : SafeK es t0 B y) : ¬ SecK t0 y := fun hs => not_safe_atom hv hs h

/-- The fresh value of a step, as an entry of its fresh values, is not an application. -/
theorem fresh_view_vec {es pre : List (Entry DFact DFact)} {r : Tamarin.Rule DFact DFact} {σ : r.Vars}
    {hs : List Nat} (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre r σ hs) {i : Nat}
    (hi : i < r.nFresh) :
    ((freshVec pre.length r.nFresh)[i]).view? AppF = none := by
  rw [hstep.fresh i hi]; exact DyLean.bytes_disjoint.app_rnd _ _

/-- A fresh value of a step other than `~rS` and `~rD` of the `SetupAfterEA` step at `pre0` is safe. -/
theorem fv_safeK {es pre0 : List (Entry DFact DFact)} {σ0 : (Rule.model sig SetupAfterEA.deep).Vars}
    {hs0 : List Nat}
    (hstep0 : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre0
      (Rule.model sig SetupAfterEA.deep) σ0 hs0) {B : Nat}
    {pre : List (Entry DFact DFact)} {r : Tamarin.Rule DFact DFact} {σ : r.Vars} {hs : List Nat}
    (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre r σ hs) {i : Nat} (hi : i < r.nFresh)
    (hr : r.name ≠ "SetupAfterEA" ∨ pre.length ≠ pre0.length ∨ (i ≠ 1 ∧ i ≠ 2)) :
    SafeK es pre0.length B (freshValue (pre.length + i) 32) := by
  refine .atom _ (DyLean.bytes_disjoint.app_rnd _ _) ?_
  rintro (he | he | he)
  · obtain ⟨hl, rfl, rfl⟩ := hstep.fresh_unique rule_names_nodup hstep0 hi (j := 1) (by decide) he
    rcases hr with hr | hr | hr
    · exact hr rfl
    · exact hr hl
    · exact hr.1 rfl
  · obtain ⟨hl, rfl, rfl⟩ := hstep.fresh_unique rule_names_nodup hstep0 hi (j := 2) (by decide) he
    rcases hr with hr | hr | hr
    · exact hr rfl
    · exact hr hl
    · exact hr.2 rfl
  · have := DyLean.bytes_disjoint.app_rnd (pre.length + i) 32
    rw [he, keyK, node_view] at this
    cases this

theorem fresh_safeK {es pre0 : List (Entry DFact DFact)} {σ0 : (Rule.model sig SetupAfterEA.deep).Vars}
    {hs0 : List Nat}
    (hstep0 : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre0
      (Rule.model sig SetupAfterEA.deep) σ0 hs0) {B : Nat}
    {pre : List (Entry DFact DFact)} {r : Tamarin.Rule DFact DFact} {σ : r.Vars} {hs : List Nat}
    (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre r σ hs) {i : Nat} (hi : i < r.nFresh)
    (hr : r.name ≠ "SetupAfterEA" ∨ pre.length ≠ pre0.length ∨ (i ≠ 1 ∧ i ≠ 2)) :
    SafeK es pre0.length B ((freshVec pre.length r.nFresh)[i]) := by
  rw [hstep.fresh i hi]; exact fv_safeK hstep0 hstep hi hr

/-- The value of a public variable of a step is safe. -/
theorem pub_safeK {es es' pre : List (Entry DFact DFact)} {ru : Tamarin.Semantics.Rule}
    {σ : (Rule.model sig ru).Vars} {hs : List Nat}
    (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre (Rule.model sig ru) σ hs)
    {v : Tamarin.Semantics.Var} (hv : v ∈ ru.varsS) (hpub : v.sort = .pub) (t0 B : Nat) :
    SafeK es' t0 B (σ v) := by
  have h := pub_of_step hstep hv hpub
  refine .atom _ ?_ ?_
  · cases hv' : (σ v).view? AppF with
    | none => rfl
    | some x => rw [eq_node_of_view hv'] at h; simp [isPub, DyLean.bytes_disjoint.lit_node] at h
  · rintro (he | he | he) <;> rw [he] at h <;>
      simp [isPub, keyK, DyLean.bytes_disjoint.lit_rnd, DyLean.bytes_disjoint.lit_node] at h

/-- A received server encryption `senc(<m(y), r2>, k)`: `y` and `r2` are safe, and the key is safe or
    the key of the `SetupAfterEA` step. -/
theorem senc_in_safeK {es : List (Entry DFact DFact)} {t0 B : Nat} {y r2 k : Bytes}
    (hy : y.view? AppF = none) (hr2 : r2.view? AppF = none)
    (h : SafeK es t0 B (appN sig "senc" [appN sig "pair" [appN sig "m" [y], r2], k])) :
    SafeK es t0 B y ∧ SafeK es t0 B r2 ∧ (SafeK es t0 B k ∨ k = keyK t0) := by
  rw [appN_of_freeSymN sig (f := "senc") (by decide), appN_of_freeSymN sig (f := "pair") (by decide),
    appN_of_freeSymN sig (f := "m") (by decide)] at h
  rcases h.node_inv rfl with hargs | hf | ⟨-, m', k', he, -, y', r2', -, hys, -, hr2s, hP⟩ |
      ⟨hf, -⟩ | ⟨hf, -⟩
  · obtain ⟨hm, hr⟩ := Safe.pair (hargs (node "pair" [node "m" [y], r2]) (by simp))
    refine ⟨?_, hr, .inl (hargs k (by simp))⟩
    rcases hm.node_inv rfl with hargs' | hf | ⟨hf, -⟩ | ⟨hf, -⟩ | ⟨hf, -⟩
    · exact hargs' _ (by simp)
    all_goals simp at hf
  · simp at hf
  · simp only [List.cons.injEq, and_true] at he
    obtain ⟨rfl, rfl⟩ := he
    rcases hP with hb | ⟨hb, -⟩
    · simp only [node_eq_node, List.cons.injEq, and_true, true_and] at hb
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hb
      exact ⟨.atom _ hy hys, .atom _ hr2 hr2s, .inr rfl⟩
    · simp [node_eq_node] at hb
  all_goals simp at hf

/-! ### The facts and messages keep the key -/

/-- What the facts may carry of the secrets of a `SetupAfterEA` step: nothing. -/
def FInvK (es : List (Entry DFact DFact)) (t0 B : Nat) (f : DFact) : Prop :=
  (f.name = "HK" → SafeK es t0 B (f.args.getD 2 (pub ""))) ∧
  (f.name = "Out_S" ∨ f.name = "Sec" ∨ f.name = "In_S" → SafeK es t0 B (f.args.getD 3 (pub "")))

/-- **The facts' invariant for the secrets of a `SetupAfterEA` step**, while the messages sent are
    safe. -/
theorem fact_invK {es : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es)
    {pre0 : List (Entry DFact DFact)} {σ0 : (Rule.model sig SetupAfterEA.deep).Vars} {hs0 : List Nat}
    (hstep0 : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre0
      (Rule.model sig SetupAfterEA.deep) σ0 hs0)
    {B N : Nat} (hmsg : ∀ n m, n < N → es[n]? = some (.net m) → SafeK es pre0.length B m) :
    ∀ g, g < N → ∀ f, es[g]? = some (.st (.user f)) → FInvK es pre0.length B f := by
  intro g
  induction g using Nat.strongRecOn with
  | _ g ih => ?_
  intro hg f hf
  obtain ⟨pre, r, σ, hs, c, hc, hstep, rfl, hk⟩ := fact_origin hes hf
  suffices hall : ∀ f ∈ r.concs σ (freshVec pre.length r.nFresh), FInvK es pre0.length B f from
    hall _ (List.getElem_mem hc)
  have hin : ∀ q x, q < pre.length → es[q]? = some (.st (.In x)) → SafeK es pre0.length B x :=
    fun q x hq hx => of_inK secK_not_safe secK_lit hes hx (fun n m hn h' => hmsg n m (by omega) h')
  have hinv : ∀ q f, q < pre.length → es[q]? = some (.st (.user f)) → FInvK es pre0.length B f :=
    fun q f hq hf => ih q (by omega) (by omega) f hf
  have hm := hstep.mem
  rule_cases hm
  all_goals try (unfold_rules; simp (config := {decide := true}) [FInvK]; done)
  all_goals unfold_rules
  all_goals simp (config := {decide := true}) [FInvK, safeK_pair, safeK_m, safeK_pub]
  all_goals have hlen := hstep.checks.1
  all_goals unfold_rules at hlen
  all_goals rcases hs with _ | ⟨g_0, _ | ⟨g_1, _ | ⟨g_2, _ | ⟨g_3, _ | ⟨g_4, hs⟩⟩⟩⟩⟩
  all_goals try (simp at hlen; done)
  all_goals try (simp only [List.length_cons, List.length_nil] at hlen; omega)
  all_goals have hp := hstep.prem
  all_goals unfold_rules at hp
  -- H_fresh: its own fresh value
  · exact fresh_safeK hstep0 hstep (i := 0) (by decide) (.inl (by decide))
  -- H_receive: a received message
  · obtain ⟨hlt, hIn⟩ := hp
    exact (safeK_pair.1 (hin _ _ hlt hIn)).2
  -- H_send_S, H_receive_S: the premise's invariant
  · obtain ⟨hlt, h0⟩ := hp
    have i0 := hinv _ _ hlt h0
    simp (config := {decide := true}) [FInvK] at i0
    exact i0
  · obtain ⟨hlt, h0⟩ := hp
    have i0 := hinv _ _ hlt h0
    simp (config := {decide := true}) [FInvK] at i0
    exact i0
  -- H_send_S2, H_send_S3, H_send_S4: known values
  · obtain ⟨⟨hlt0, h0⟩, hlt1, h1⟩ := hp
    have i0 := hinv _ _ hlt0 h0
    simp (config := {decide := true}) [FInvK] at i0
    have i1 := hinv _ _ hlt1 h1
    simp (config := {decide := true}) [FInvK] at i1
    exact ⟨i0, i1⟩
  · obtain ⟨⟨hlt0, h0⟩, ⟨hlt1, h1⟩, hlt2, h2⟩ := hp
    have i0 := hinv _ _ hlt0 h0
    simp (config := {decide := true}) [FInvK] at i0
    have i1 := hinv _ _ hlt1 h1
    simp (config := {decide := true}) [FInvK] at i1
    have i2 := hinv _ _ hlt2 h2
    simp (config := {decide := true}) [FInvK] at i2
    exact ⟨i0, i1, i2⟩
  · obtain ⟨⟨hlt0, h0⟩, ⟨hlt1, h1⟩, ⟨hlt2, h2⟩, hlt3, h3⟩ := hp
    have i0 := hinv _ _ hlt0 h0
    simp (config := {decide := true}) [FInvK] at i0
    have i1 := hinv _ _ hlt1 h1
    simp (config := {decide := true}) [FInvK] at i1
    have i2 := hinv _ _ hlt2 h2
    simp (config := {decide := true}) [FInvK] at i2
    have i3 := hinv _ _ hlt3 h3
    simp (config := {decide := true}) [FInvK] at i3
    exact ⟨i0, i1, i2, i3⟩
  -- H_receive_S2, H_receive_S4: the received tuple
  · obtain ⟨hlt, h0⟩ := hp
    have i0 := hinv _ _ hlt h0
    simp (config := {decide := true}) [FInvK, safeK_pair] at i0
    exact i0
  · obtain ⟨hlt, h0⟩ := hp
    have i0 := hinv _ _ hlt h0
    simp (config := {decide := true}) [FInvK, safeK_pair] at i0
    exact i0
  -- ChanOut_S, ChanIn_S: the premise's invariant
  · obtain ⟨hlt, h0⟩ := hp
    have i0 := hinv _ _ hlt h0
    simp (config := {decide := true}) [FInvK] at i0
    exact i0
  · obtain ⟨hlt, h0⟩ := hp
    have i0 := hinv _ _ hlt h0
    simp (config := {decide := true}) [FInvK] at i0
    exact i0
  -- SetupAfterEA: public names, and its fresh `~m`
  · exact ⟨pub_safeK hstep (by decide) rfl _ _, pub_safeK hstep (by decide) rfl _ _,
      pub_safeK hstep (by decide) rfl _ _,
      fresh_safeK hstep0 hstep (i := 0) (by decide) (.inr (.inr ⟨by decide, by decide⟩)),
      pub_safeK hstep (by decide) rfl _ _, pub_safeK hstep (by decide) rfl _ _⟩
  -- D_15: the message of the received server encryption
  · obtain ⟨⟨hlt0, hAg⟩, hlt1, h1⟩ := hp
    obtain ⟨hy, -, -⟩ := senc_in_safeK (fresh_view hstep (v := ⟨"m", .fresh⟩) (by decide) rfl)
      (fresh_view hstep (v := ⟨"rS2", .fresh⟩) (by decide) rfl) (hin _ _ hlt1 h1)
    exact hy

/-- **Messages sent before `B` are safe for the secrets of a `SetupAfterEA` step of `'Human'`.** -/
theorem msg_safeK {es : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es)
    (hInf : ∀ (x : Nat), ¬ActionAt (build es) x (LAction.user (⟨"H", false, [pub "Human"]⟩ : DFact)))
    (hSIK : ∀ (b : Bytes) (n : Nat), ActionAt (build es) n (LAction.user (⟨"H", false, [b]⟩ : DFact)) →
      ∃ n_1, ActionAt (build es) n_1 (LAction.user (⟨"Setup", false, [b]⟩ : DFact)) ∧ n_1 < n)
    (hNSR : ∀ (b b_1 b_2 b_3 b_4 b_5 b_6 b_7 : Bytes) (n n_1 : Nat),
      ActionAt (build es) n (LAction.user (⟨"Roles", false, [b, b_2, b_4, b_6]⟩ : DFact)) →
      ActionAt (build es) n_1 (LAction.user (⟨"Roles", false, [b_1, b_3, b_5, b_7]⟩ : DFact)) →
        ¬b = b_2 ∧ ¬b = b_3 ∧ ¬b = b_4 ∧ ¬b = b_5 ∧ ¬b = b_6 ∧ ¬b = b_7 ∧ ¬b_2 = b_4 ∧ ¬b_2 = b_5 ∧
          ¬b_2 = b_6 ∧ ¬b_2 = b_7 ∧ ¬b_4 = b_6 ∧ ¬b_4 = b_7)
    (hDP : ∀ (b b_1 b_2 b_3 : Bytes) (n n_1 n_2 n_3 : Nat),
      ActionAt (build es) n (LAction.user (⟨"Device", false, [b_1, b]⟩ : DFact)) →
      ActionAt (build es) n_1 (LAction.user (⟨"D", false, [b]⟩ : DFact)) →
      ActionAt (build es) n_2 (LAction.user (⟨"D", false, [b]⟩ : DFact)) →
      ActionAt (build es) n_3 (LAction.user (⟨"DfromHx", false, [b, b_1, b_2, b_3]⟩ : DFact)) →
      n < n_1 → n_1 < n_3 → n < n_2 → n_2 < n_3 → n_1 = n_2)
    {pre0 : List (Entry DFact DFact)} {σ0 : (Rule.model sig SetupAfterEA.deep).Vars} {hs0 : List Nat}
    (hstep0 : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre0
      (Rule.model sig SetupAfterEA.deep) σ0 hs0)
    (hH0 : σ0 ⟨"H", .pub⟩ = pub "Human") {B : Nat} :
    ∀ (n : Nat) (m : Bytes), n < B → es[n]? = some (.net m) → SafeK es pre0.length B m := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih => ?_
  intro m hn hm
  have hmsg : ∀ n' m', n' < n → es[n']? = some (.net m') → SafeK es pre0.length B m' :=
    fun n' m' h1 h2 => ih n' h1 m' (by omega) h2
  have hfi := fact_invK hes hstep0 hmsg
  rcases net_origin hes hm with ⟨pre, s, hpfx, rfl, rfl⟩ | ⟨pre, r, σ, hs, o, ho, hstep, rfl, hpos⟩
  · refine .atom _ (DyLean.bytes_disjoint.app_rnd _ _) ?_
    rintro (he | he | he)
    · exact hstep0.fresh_ne_rand (i := 1) (by decide) hpfx he.symm
    · exact hstep0.fresh_ne_rand (i := 2) (by decide) hpfx he.symm
    · have := DyLean.bytes_disjoint.app_rnd pre.length s
      rw [he, keyK, node_view] at this
      cases this
  have hin : ∀ q x, q < pre.length → es[q]? = some (.st (.In x)) → SafeK es pre0.length B x :=
    fun q x hq hx => of_inK secK_not_safe secK_lit hes hx (fun n' m' h' h'' => hmsg n' m' (by omega) h'')
  have hinv : ∀ q f, q < pre.length → es[q]? = some (.st (.user f)) → FInvK es pre0.length B f :=
    fun q f hq hf => hfi q (by omega) f hf
  suffices hall : ∀ m ∈ r.outs σ (freshVec pre.length r.nFresh), SafeK es pre0.length B m from
    hall _ (List.getElem_mem ho)
  have hm := hstep.mem
  rule_cases hm
  all_goals try (unfold_rules; done)
  all_goals unfold_rules
  all_goals try simp (config := {decide := true}) [safeK_pair, safeK_m, safeK_pub, safeK_pk]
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
    simp (config := {decide := true}) [FInvK] at i0
    exact ⟨pub_safeK hstep (by decide) rfl _ _, i0⟩
  -- ChanOut_A: no rule concludes `Out_A`
  · obtain ⟨hlt, h0⟩ := hp
    obtain ⟨pre1, r1, σ1, hs1, c1, hc1, hstep1, hf1, -⟩ := fact_origin hes h0
    have hm1 := hstep1.mem
    rule_cases hm1
    all_goals (have hmem : _ ∈ _ := List.getElem_mem hc1; rw [hf1] at hmem)
    all_goals try (unfold_rules at hmem; done)
    all_goals unfold_rules at hmem
  -- D_17: under another key, safe values; under the key, an `m(~m)` that `'Human'` sent before
  · obtain ⟨pre15, σ15, hs15, pre0', σ0', hs0', q, hstep15, hstep0', -, -, -, hH0', -, hrS, hrD, hq, hIn, -,
      -⟩ := d17_chain hes hstep
    have hmv := fresh_view hstep (v := ⟨"m", .fresh⟩) (by decide) rfl
    have hrv := fresh_view hstep (v := ⟨"rS2", .fresh⟩) (by decide) rfl
    obtain ⟨hy, hr2, hk⟩ := senc_in_safeK hmv hrv (hin q _ hq hIn)
    rcases hk with hk | hk
    · exact safeK_senc_of (safeK_f.2 (safeK_pair.2 ⟨safeK_m.2 hy, hr2⟩)) hk
    · rw [hrS, hrD] at hk
      simp only [keyK, appN_of_freeSymN sig (f := "f") (by decide),
          appN_of_freeSymN sig (f := "pair") (by decide),
        node_eq_node, List.cons.injEq, and_true, true_and] at hk
      have hl := (hstep0'.fresh_unique rule_names_nodup hstep0 (i := 1) (j := 1) (by decide) (by decide)
        hk.1).1
      have he := hstep0'.conc_eq hstep0 hl 0 (by unfold_rules) (by unfold_rules)
      unfold_rules at he
      have hHum : σ ⟨"H", .pub⟩ = pub "Human" := hH0'.symm.trans (he.2.1.trans hH0)
      obtain ⟨i, hi, hsend⟩ := d17_send hes hInf hSIK hNSR hDP hstep hHum
      rw [hrS, hrD, hl]
      simp only [appN_of_freeSymN sig (f := "senc") (by decide), appN_of_freeSymN sig (f := "f") (by decide),
        appN_of_freeSymN sig (f := "pair") (by decide), appN_of_freeSymN sig (f := "m") (by decide)]
      exact .senc _ _ (.inr (.inr rfl)) ⟨_, _, hmv, not_secK_of_safe hmv hy, hrv, not_secK_of_safe hrv hr2,
        .inr ⟨rfl, i, by omega, hsend⟩⟩
  -- S_13: under the key of the `SetupAfterEA` step, the server's encryption; else safe values
  · obtain ⟨⟨hlt0, hAg⟩, hlt1, hIn⟩ := hp
    have hx := hin _ _ hlt1 hIn
    rw [safeK_m] at hx
    have hmv := fresh_view hstep (v := ⟨"m", .fresh⟩) (by decide) rfl
    have hr := fresh_safeK hstep0 hstep (B := B) (i := 0) (by decide) (.inl (by decide))
    have hrv := fresh_view_vec hstep (i := 0) (by decide)
    obtain ⟨pre0', σ0', hs0', hstep0', -, hrS, hrD⟩ := s13_setup hes hstep
    rw [hrS, hrD]
    by_cases hl : pre0'.length = pre0.length
    · rw [hl]
      simp only [appN_of_freeSymN sig (f := "senc") (by decide), appN_of_freeSymN sig (f := "f") (by decide),
        appN_of_freeSymN sig (f := "pair") (by decide), appN_of_freeSymN sig (f := "m") (by decide)]
      exact .senc _ _ (.inr (.inr rfl)) ⟨_, _, hmv, not_secK_of_safe hmv hx, hrv, not_secK_of_safe hrv hr,
        .inl rfl⟩
    · exact safeK_senc_of (safeK_pair.2 ⟨safeK_m.2 hx, hr⟩)
        (safeK_f.2 (safeK_pair.2 ⟨fv_safeK hstep0 hstep0' (i := 1) (by decide) (.inr (.inl hl)),
          fv_safeK hstep0 hstep0' (i := 2) (by decide) (.inr (.inl hl))⟩))
  -- H_12: the `m(~m)` of a `SetupAfterEA` step
  · obtain ⟨pre0', σ0', hs0', hstep0', hm0⟩ := h12_setup hes hstep
    rw [hm0]
    exact fv_safeK hstep0 hstep0' (i := 0) (by decide) (.inr (.inr ⟨by decide, by decide⟩))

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
  obtain ⟨hInf, hSIK, -, hNSR, -, hDP⟩ := hres'
  simp (config := {decide := true}) [Theory.formula, Formula.dsl, only_infallible_humans.deep,
      setup_for_IK.deep,
    notSameRole.deep, DeviceProcessing.deep, updTime, updEnv, Term.ev] at hInf hSIK hNSR hDP
  simp (config := {decide := true}) [Formula.dsl, updTime, updEnv, Term.ev, DyLean.theoryData]
  intro S m k hact
  -- `Commit(S, 'Human', m)` is logged by `S_19`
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
  obtain ⟨⟨hlt6_0, hAg6⟩, hlt6, hIn6⟩ := hp6
  -- `AgSt_S14` comes from `S_13`, whose state comes from a `SetupAfterEA` of `'Human'`
  obtain ⟨pre2, r2, σ2, hs2, c2, hc2, hstep2, hf2, hk2⟩ := fact_origin hes hAg6
  have hm2 := hstep2.mem
  rule_cases hm2
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc2; rw [hf2] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨-, -, -, hH2, -, hrS2, hrD2, -, -⟩ := hmem
  obtain ⟨pre0, σ0, hs0, hstep0, hH0, hrS0, hrD0⟩ := s13_setup hes hstep2
  have hHum0 : σ0 ⟨"H", .pub⟩ = pub "Human" := hH0.trans (hH2.symm.trans hact6.2.1.symm)
  -- the server's input is the device's encryption under the key, for an `m` that `'Human'` sent
  have hx := of_inK (Sec := SecK pre0.length) (Prot := ProtK es pre0.length k) secK_not_safe secK_lit hes
    hIn6 (fun n m hn h => msg_safeK hes hInf hSIK hNSR hDP hstep0 hHum0 n m (by omega) h)
  rw [hrS2, hrD2, hrS0, hrD0] at hx
  simp only [appN_of_freeSymN sig (f := "senc") (by decide), appN_of_freeSymN sig (f := "f") (by decide),
    appN_of_freeSymN sig (f := "pair") (by decide), appN_of_freeSymN sig (f := "m") (by decide)] at hx
  rcases hx.node_inv rfl with hargs | hf | ⟨-, m', k', he, -, y, r2, -, -, -, -, hP⟩ | ⟨hf, -⟩ | ⟨hf, -⟩
  · exact absurd (hargs (keyK pre0.length) (by simp [keyK])) (secK_not_safe _ (.inr (.inr rfl)))
  · simp at hf
  · simp only [List.cons.injEq, and_true] at he
    obtain ⟨rfl, rfl⟩ := he
    rcases hP with hb | ⟨hb, i, hi, hsend⟩
    · simp [node_eq_node] at hb
    · simp only [node_eq_node, List.cons.injEq, and_true, true_and] at hb
      rw [← hb.1.1] at hsend
      exact ⟨pub "m", i, by rw [hact6.2.2]; exact hsend, hi⟩
  all_goals simp at hf

/-- **`message_authentication`**: the model's proof, carried over by `semantics_iff`. -/
theorem message_authentication_proof : message_authentication :=
  (DyLean.semantics_iff _ (by simp [DyLean.theoryData, deep]) (by decide +kernel)).2 message_authentication_model

end MPAuth_MA_infallible
