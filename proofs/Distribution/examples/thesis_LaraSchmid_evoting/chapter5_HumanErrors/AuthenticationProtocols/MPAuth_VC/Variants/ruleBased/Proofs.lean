/- Proofs about `MPAuth_VC.spthy` read with `-D=ruleBased`
(`examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/AuthenticationProtocols/MPAuth_VC+ruleBased.spthy`).

Tamarin's proofs of the lemmas below hold of this configuration only: the file's proofs do not
give them (design decision D415). Each is proved in the DyLean model that `#tamarin_dylean`
derives from the configuration's theory, with Bob DyLean's method: `<lemma>_model` follows a
trace back through the rule instances that logged its actions and concluded their premises, and
uses the restrictions; `<lemma>_proof` carries it to Tamarin's semantics with the model's
`semantics_iff`, which `#tamarin_model_correspondence` proves for this theory. -/
import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.MPAuth_VC.Variants.ruleBased.Theory
import TamarinDyLean.DyLeanProof
import TamarinDyLean.Traces.Origin
import TamarinDyLean.ProtocolProofs.Secrecy

#tamarin_dylean MPAuth_VC_ruleBased.deep as MPAuth_VC_ruleBased.DyLean

namespace MPAuth_VC_ruleBased.DyLean
#tamarin_model_correspondence
end MPAuth_VC_ruleBased.DyLean

namespace MPAuth_VC_ruleBased
open Tamarin Tamarin.Semantics TamarinDyLean DY

/-- The rules' data, unfolded: premises, actions and conclusions of an instance as `DFact`s. -/
syntax "unfold_rules" (Lean.Parser.Tactic.location)? : tactic

set_option hygiene false in
macro_rules
  | `(tactic| unfold_rules $[$loc]?) => `(tactic| simp (config := {decide := true}) [Rule.model,
      H_fresh.deep, H_send.deep, H_receive.deep, H_send_S.deep, H_receive_S.deep, H_send_S2.deep,
      H_send_S3.deep, H_send_S4.deep, H_receive_S2.deep, H_receive_S4.deep, ChanOut_S.deep,
      ChanIn_S.deep, ChanOut_C.deep, ChanIn_C.deep, ChanIn_CAdv.deep, ChanOut_A.deep,
      ChanIn_A.deep, publickeyinfrastructure.deep, SetupAfterEA.deep, D_12.deep, D_14.deep,
      S_10.deep, S_16.deep, H_9.deep, H_13.deep, Rule.premE, Rule.factE, Prem.fact, Term.ev,
      Term.evs, Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go] $[$loc]?)

/-- The rule of a step: one of the theory's rules. -/
syntax "rule_cases" ident : tactic

set_option hygiene false in
macro_rules
  | `(tactic| rule_cases $h) => `(tactic| (simp only [deep, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at $h:ident; rcases $h:ident with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl))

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

/-- The state of an `S_10` step comes from a `SetupAfterEA` step, for the same human: its `~rS` and
    `~rD`. -/
theorem s10_setup {es pre : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es)
    {σ : (Rule.model sig S_10.deep).Vars} {hs : List Nat}
    (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre (Rule.model sig S_10.deep) σ hs) :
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
  obtain ⟨-, -, hH, -, -, hrS, hrD⟩ := hmem
  exact ⟨pre0, σ0, hs0, hstep0, hH.symm, hrS.trans (hstep0.fresh 1 (by decide)),
    hrD.trans (hstep0.fresh 2 (by decide))⟩

/-- The state of a `D_12` step comes from a `SetupAfterEA` step, for the same human: its `~rS` and
    `~rD`. -/
theorem d12_setup {es pre : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es)
    {σ : (Rule.model sig D_12.deep).Vars} {hs : List Nat}
    (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre (Rule.model sig D_12.deep) σ hs) :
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
  obtain ⟨-, hH, -, -, -, -, hrS, hrD⟩ := hmem
  exact ⟨pre0, σ0, hs0, hstep0, hH.symm, hrS.trans (hstep0.fresh 1 (by decide)),
    hrD.trans (hstep0.fresh 2 (by decide))⟩

/-- The trained human sends the message assigned to that human by setup. -/
theorem h9_setup {es pre : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es)
    {σ : (Rule.model sig H_9.deep).Vars} {hs : List Nat}
    (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre (Rule.model sig H_9.deep) σ hs) :
    ∃ (pre0 : List (Entry DFact DFact)) (σ0 : (Rule.model sig SetupAfterEA.deep).Vars) (hs0 : List Nat),
      StepAt (List.map (Rule.model deep.sig) deep.rules) es pre0
        (Rule.model sig SetupAfterEA.deep) σ0 hs0 ∧ σ0 ⟨"H", .pub⟩ = σ ⟨"H", .pub⟩ ∧
      σ ⟨"m", .fresh⟩ = freshValue pre0.length 32 := by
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
  obtain ⟨hH, -, -, -, hm, -, -⟩ := hmem
  exact ⟨pre0, σ0, hs0, hstep0, hH.symm, hm.trans (hstep0.fresh 0 (by decide))⟩

/-- The state of a `D_14` step comes from a `D_12` step, whose `~vc` it holds, and whose state comes
    from a `SetupAfterEA` step; the `D_12` step received the server's encryption before. -/
theorem d14_chain {es pre : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es)
    {σ : (Rule.model sig D_14.deep).Vars} {hs : List Nat}
    (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre (Rule.model sig D_14.deep) σ hs) :
    ∃ (pre12 : List (Entry DFact DFact)) (σ12 : (Rule.model sig D_12.deep).Vars) (hs12 : List Nat)
      (pre0 : List (Entry DFact DFact)) (σ0 : (Rule.model sig SetupAfterEA.deep).Vars) (hs0 : List Nat)
          (q : Nat),
      StepAt (List.map (Rule.model deep.sig) deep.rules) es pre12 (Rule.model sig D_12.deep) σ12 hs12 ∧
      StepAt (List.map (Rule.model deep.sig) deep.rules) es pre0 (Rule.model sig SetupAfterEA.deep) σ0 hs0 ∧
      σ12 ⟨"H", .pub⟩ = σ ⟨"H", .pub⟩ ∧ σ12 ⟨"m", .fresh⟩ = σ ⟨"m", .fresh⟩ ∧
      σ ⟨"vc", .fresh⟩ = freshValue pre12.length 32 ∧ σ0 ⟨"H", .pub⟩ = σ ⟨"H", .pub⟩ ∧
      σ ⟨"rS", .fresh⟩ = freshValue (pre0.length + 1) 32 ∧
      σ ⟨"rD", .fresh⟩ = freshValue (pre0.length + 2) 32 ∧ q < pre.length ∧
      es[q]? = some (.st (.In (appN sig "senc" [appN sig "pair" [appN sig "m" [σ ⟨"m", .fresh⟩],
        σ ⟨"rS2", .fresh⟩], appN sig "f" [appN sig "pair" [σ ⟨"rS", .fresh⟩, σ ⟨"rD", .fresh⟩]]]))) := by
  have hlen := hstep.checks.1
  unfold_rules at hlen
  obtain ⟨g0, g1, rfl⟩ : ∃ g0 g1, hs = [g0, g1] := by
    match hs, hlen with | [g0, g1], _ => exact ⟨g0, g1, rfl⟩
  have hp := hstep.prem
  unfold_rules at hp
  obtain ⟨⟨hlt0, hAg⟩, -⟩ := hp
  obtain ⟨pre12, r12, σ12, hs12, c12, hc12, hstep12, hf12, hk12⟩ := fact_origin hes hAg
  have hm12 := hstep12.mem
  rule_cases hm12
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc12; rw [hf12] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨-, hH, -, -, -, -, hrS, hrD, hm, hrS2, hvc⟩ := hmem
  obtain ⟨pre0, σ0, hs0, hstep0, hH0, hrS0, hrD0⟩ := d12_setup hes hstep12
  have hlen12 := hstep12.checks.1
  unfold_rules at hlen12
  obtain ⟨g12_0, g12_1, rfl⟩ : ∃ g12_0 g12_1, hs12 = [g12_0, g12_1] := by
    match hs12, hlen12 with | [g12_0, g12_1], _ => exact ⟨g12_0, g12_1, rfl⟩
  have hp12 := hstep12.prem
  unfold_rules at hp12
  obtain ⟨-, hlt12, hIn12⟩ := hp12
  refine ⟨pre12, σ12, [g12_0, g12_1], pre0, σ0, hs0, g12_1, hstep12, hstep0, hH.symm, hm.symm,
    hvc.trans (hstep12.fresh 0 (by decide)), hH0.trans hH.symm, hrS.trans hrS0, hrD.trans hrD0,
    by have : (Rule.model sig D_12.deep).nFresh = 1 := by decide
       omega, ?_⟩
  rw [hm, hrS2, hrS, hrD]
  exact hIn12

/-! ### Values that do not reveal one fresh value -/

/-- Values that do not reveal the fresh value `freshValue t0 32`; no encryption under it. -/
abbrev SafeA (t0 : Nat) : Bytes → Prop := Safe (· = freshValue t0 32) (fun _ => False)

theorem safeA_pub (t0 : Nat) (a : String) : SafeA t0 (pub a) := by
  refine .atom _ (DyLean.bytes_disjoint.app_lit _) (fun h => ?_)
  have := congrArg (fun b => (Literal.bytesToLiteral b : Option ByteArray)) h
  simp [pub, Literal.bytesToLiteral_literalToBytes, DyLean.bytes_disjoint.lit_rnd] at this

theorem not_safeA (t0 : Nat) : ¬ SafeA t0 (freshValue t0 32) := fun h =>
  h.not_sec (fun b hb => by rw [hb]; exact DyLean.bytes_disjoint.app_rnd _ _) rfl

theorem safeA_pair {t0 : Nat} {a b : Bytes} :
    SafeA t0 (appN sig "pair" [a, b]) ↔ SafeA t0 a ∧ SafeA t0 b := by
  rw [appN_of_freeSymN sig (f := "pair") (by decide)]
  exact ⟨Safe.pair, fun ⟨ha, hb⟩ => Safe.node2 _ ha hb⟩

theorem safeA_m {t0 : Nat} {a : Bytes} : SafeA t0 (appN sig "m" [a]) ↔ SafeA t0 a := by
  rw [appN_of_freeSymN sig (f := "m") (by decide)]
  refine ⟨fun h => ?_, fun h => .app _ _ (by simpa using h)⟩
  rcases h.node_inv rfl with hargs | hf | ⟨hf, -⟩ | ⟨hf, -⟩ | ⟨hf, -⟩
  · exact hargs _ (by simp)
  all_goals simp at hf

theorem safeA_f {t0 : Nat} {a : Bytes} : SafeA t0 (appN sig "f" [a]) ↔ SafeA t0 a := by
  rw [appN_of_freeSymN sig (f := "f") (by decide)]
  refine ⟨fun h => ?_, fun h => .app _ _ (by simpa using h)⟩
  rcases h.node_inv rfl with hargs | hf | ⟨hf, -⟩ | ⟨hf, -⟩ | ⟨hf, -⟩
  · exact hargs _ (by simp)
  all_goals simp at hf

theorem safeA_senc {t0 : Nat} {a b : Bytes} :
    SafeA t0 (appN sig "senc" [a, b]) ↔ SafeA t0 a ∧ SafeA t0 b := by
  rw [appN_of_freeSymN sig (f := "senc") (by decide)]
  refine ⟨fun h => ?_, fun ⟨ha, hb⟩ => Safe.node2 _ ha hb⟩
  rcases h.node_inv rfl with hargs | hf | ⟨-, -, -, -, -, hP⟩ | ⟨hf, -⟩ | ⟨hf, -⟩
  · exact ⟨hargs _ (by simp), hargs _ (by simp)⟩
  · simp at hf
  · exact hP.elim
  all_goals simp at hf

theorem safeA_pk {t0 : Nat} {a : Bytes} : SafeA t0 (appN sig "pk" [a]) ↔ True := by
  rw [appN_of_freeSymN sig (f := "pk") (by decide)]
  exact ⟨fun _ => trivial, fun _ => .hidden _ _ (by simp)⟩

/-- A fresh value of a step is not the fresh value of index `j` of another step, or of another
    index. -/
theorem fv_safeA {es pre0 : List (Entry DFact DFact)} {r0 : Tamarin.Rule DFact DFact} {σ0 : r0.Vars}
    {hs0 : List Nat} (hstep0 : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre0 r0 σ0 hs0)
    {j : Nat} (hj : j < r0.nFresh)
    {pre : List (Entry DFact DFact)} {r : Tamarin.Rule DFact DFact} {σ : r.Vars} {hs : List Nat}
    (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre r σ hs) {i : Nat} (hi : i < r.nFresh)
    (hr : r.name ≠ r0.name ∨ pre.length ≠ pre0.length ∨ i ≠ j) :
    SafeA (pre0.length + j) (freshValue (pre.length + i) 32) := by
  refine .atom _ (DyLean.bytes_disjoint.app_rnd _ _) (fun he => ?_)
  obtain ⟨hl, rfl, rfl⟩ := hstep.fresh_unique rule_names_nodup hstep0 hi hj he
  rcases hr with hr | hr | hr
  · exact hr rfl
  · exact hr hl
  · exact hr rfl

theorem fresh_safeA {es pre0 : List (Entry DFact DFact)} {r0 : Tamarin.Rule DFact DFact} {σ0 : r0.Vars}
    {hs0 : List Nat} (hstep0 : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre0 r0 σ0 hs0)
    {j : Nat} (hj : j < r0.nFresh)
    {pre : List (Entry DFact DFact)} {r : Tamarin.Rule DFact DFact} {σ : r.Vars} {hs : List Nat}
    (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre r σ hs) {i : Nat} (hi : i < r.nFresh)
    (hr : r.name ≠ r0.name ∨ pre.length ≠ pre0.length ∨ i ≠ j) :
    SafeA (pre0.length + j) ((freshVec pre.length r.nFresh)[i]) := by
  rw [hstep.fresh i hi]; exact fv_safeA hstep0 hj hstep hi hr

/-- The fresh value of a step is a fresh value of a step. -/
theorem secA_fresh {es pre0 : List (Entry DFact DFact)} {r0 : Tamarin.Rule DFact DFact} {σ0 : r0.Vars}
    {hs0 : List Nat} (hstep0 : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre0 r0 σ0 hs0)
    {j : Nat} (hj : j < r0.nFresh) :
    ∀ b, b = freshValue (pre0.length + j) 32 → FreshAt (List.map (Rule.model deep.sig) deep.rules) es b := by
  intro b hb
  subst hb
  exact hstep0.freshAt hj

/-- The value of a public variable of a step is safe. -/
theorem pub_safeA {es pre : List (Entry DFact DFact)} {ru : Tamarin.Semantics.Rule}
    {σ : (Rule.model sig ru).Vars} {hs : List Nat}
    (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre (Rule.model sig ru) σ hs)
    {v : Tamarin.Semantics.Var} (hv : v ∈ ru.varsS) (hpub : v.sort = .pub) (t0 : Nat) : SafeA t0 (σ v) :=
  Safe.pub DyLean.bytes_disjoint (fun _ hb => ⟨t0, 32, hb⟩) (pub_of_step hstep hv hpub)

/-! ### The verification code of a `D_12` step reaches only its human, with the message -/

/-- What the facts may carry of the verification code `freshValue t 32` of a `D_12` step for the
    human `h` and the message `m(y)`: it travels only to `h`, labelled `<'vc', 'm'>`, together with
    `m(y)`. -/
def FInvV (t : Nat) (h y : Bytes) (f : DFact) : Prop :=
  (f.name = "HK" → SafeA t (f.args.getD 2 (pub ""))) ∧
  (f.name = "Out_S" ∨ f.name = "Sec" ∨ f.name = "In_S" → SafeA t (f.args.getD 3 (pub "")) ∨
    (f.args.getD 1 (pub "") = h ∧ f.args.getD 2 (pub "") = appN sig "pair" [pub "vc", pub "m"] ∧
      f.args.getD 3 (pub "") = appN sig "pair" [freshValue t 32, appN sig "m" [y]]))

/-- **The facts' invariant for the verification code of a `D_12` step**, while the messages sent
    are safe and its human never receives its message. -/
theorem fact_invV {es : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es)
    {pre12 : List (Entry DFact DFact)} {σ12 : (Rule.model sig D_12.deep).Vars} {hs12 : List Nat}
    (hstep12 : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre12
      (Rule.model sig D_12.deep) σ12 hs12)
    (hnoR : ∀ r, ¬ ActionAt (build es) r (LAction.user
      (⟨"Receive", false, [σ12 ⟨"H", .pub⟩, pub "m", appN sig "m" [σ12 ⟨"m", .fresh⟩]]⟩ : DFact)))
    {N : Nat} (hmsg : ∀ n m, n < N → es[n]? = some (.net m) → SafeA pre12.length m) :
    ∀ g, g < N → ∀ f, es[g]? = some (.st (.user f)) →
      FInvV pre12.length (σ12 ⟨"H", .pub⟩) (σ12 ⟨"m", .fresh⟩) f := by
  intro g
  induction g using Nat.strongRecOn with
  | _ g ih => ?_
  intro hg f hf
  obtain ⟨pre, r, σ, hs, c, hc, hstep, rfl, hk⟩ := fact_origin hes hf
  suffices hall : ∀ f ∈ r.concs σ (freshVec pre.length r.nFresh),
      FInvV pre12.length (σ12 ⟨"H", .pub⟩) (σ12 ⟨"m", .fresh⟩) f from
    hall _ (List.getElem_mem hc)
  have hin : ∀ q x, q < pre.length → es[q]? = some (.st (.In x)) → SafeA pre12.length x :=
    fun q x hq hx => Safe.of_in DyLean.trace_disjoint attacker_exact DyLean.bytes_disjoint sig_builtin rfl hes
      (secA_fresh hstep12 (j := 0) (by decide)) hx (fun n m hn h' => hmsg n m (by omega) h')
  have hinv : ∀ q f, q < pre.length → es[q]? = some (.st (.user f)) →
      FInvV pre12.length (σ12 ⟨"H", .pub⟩) (σ12 ⟨"m", .fresh⟩) f :=
    fun q f hq hf => ih q (by omega) (by omega) f hf
  have hm := hstep.mem
  rule_cases hm
  all_goals try (unfold_rules; simp (config := {decide := true}) [FInvV]; done)
  all_goals unfold_rules
  all_goals simp (config := {decide := true}) [FInvV, safeA_pair, safeA_m, safeA_pub]
  all_goals have hlen := hstep.checks.1
  all_goals unfold_rules at hlen
  all_goals rcases hs with _ | ⟨g_0, _ | ⟨g_1, _ | ⟨g_2, _ | ⟨g_3, _ | ⟨g_4, hs⟩⟩⟩⟩⟩
  all_goals try (simp at hlen; done)
  all_goals try (simp only [List.length_cons, List.length_nil] at hlen; omega)
  all_goals have hp := hstep.prem
  all_goals unfold_rules at hp
  -- H_fresh: its own fresh value
  · exact fresh_safeA hstep12 (j := 0) (by decide) hstep (i := 0) (by decide) (.inl (by decide))
  -- H_receive: a received message
  · obtain ⟨hlt, hIn⟩ := hp
    exact (safeA_pair.1 (hin _ _ hlt hIn)).2
  -- H_send_S: a known value
  · obtain ⟨hlt, h0⟩ := hp
    have i0 := hinv _ _ hlt h0
    simp (config := {decide := true}) [FInvV] at i0
    exact .inl i0
  -- H_receive_S: the label of the code is a pair, not a public name
  · obtain ⟨hlt, h0⟩ := hp
    have i0 := hinv _ _ hlt h0
    simp (config := {decide := true}) [FInvV] at i0
    rcases i0 with h | ⟨-, hx1, -⟩
    · exact h
    · have hp1 := pub_of_step hstep (v := ⟨"x.1", .pub⟩) (by decide) rfl
      rw [hx1, pair_not_pub] at hp1
      cases hp1
  -- H_send_S2
  · obtain ⟨⟨hlt0, h0⟩, hlt1, h1⟩ := hp
    have i0 := hinv _ _ hlt0 h0
    simp (config := {decide := true}) [FInvV] at i0
    have i1 := hinv _ _ hlt1 h1
    simp (config := {decide := true}) [FInvV] at i1
    exact .inl ⟨i0, i1⟩
  -- H_send_S3
  · obtain ⟨⟨hlt0, h0⟩, ⟨hlt1, h1⟩, hlt2, h2⟩ := hp
    have i0 := hinv _ _ hlt0 h0
    simp (config := {decide := true}) [FInvV] at i0
    have i1 := hinv _ _ hlt1 h1
    simp (config := {decide := true}) [FInvV] at i1
    have i2 := hinv _ _ hlt2 h2
    simp (config := {decide := true}) [FInvV] at i2
    exact ⟨i0, i1, i2⟩
  -- H_send_S4
  · obtain ⟨⟨hlt0, h0⟩, ⟨hlt1, h1⟩, ⟨hlt2, h2⟩, hlt3, h3⟩ := hp
    have i0 := hinv _ _ hlt0 h0
    simp (config := {decide := true}) [FInvV] at i0
    have i1 := hinv _ _ hlt1 h1
    simp (config := {decide := true}) [FInvV] at i1
    have i2 := hinv _ _ hlt2 h2
    simp (config := {decide := true}) [FInvV] at i2
    have i3 := hinv _ _ hlt3 h3
    simp (config := {decide := true}) [FInvV] at i3
    exact ⟨i0, i1, i2, i3⟩
  -- H_receive_S2: the human would receive the message
  · obtain ⟨hlt, h0⟩ := hp
    have i0 := hinv _ _ hlt h0
    simp (config := {decide := true}) [FInvV, safeA_pair] at i0
    rcases i0 with h | ⟨hH, ⟨-, hy1⟩, -, hy2⟩
    · exact h
    · have hr := act_of_step hstep
        (a := ⟨"Receive", false, [σ ⟨"H", .pub⟩, σ ⟨"y.1", .pub⟩, σ ⟨"y.2", .msg⟩]⟩) (by unfold_rules)
      rw [hH, hy1, hy2] at hr
      exact absurd hr (hnoR _)
  -- H_receive_S4: a four-tuple is not the code's label
  · obtain ⟨hlt, h0⟩ := hp
    have i0 := hinv _ _ hlt h0
    simp (config := {decide := true}) [FInvV, safeA_pair] at i0
    exact i0
  -- ChanOut_S, ChanIn_S: the premise's invariant
  · obtain ⟨hlt, h0⟩ := hp
    have i0 := hinv _ _ hlt h0
    simp (config := {decide := true}) [FInvV] at i0
    exact i0
  · obtain ⟨hlt, h0⟩ := hp
    have i0 := hinv _ _ hlt h0
    simp (config := {decide := true}) [FInvV] at i0
    exact i0
  -- SetupAfterEA: public names, and a fresh value
  · exact ⟨pub_safeA hstep (by decide) rfl _, pub_safeA hstep (by decide) rfl _,
      pub_safeA hstep (by decide) rfl _,
      fresh_safeA hstep12 (j := 0) (by decide) hstep (i := 0) (by decide) (.inl (by decide)),
      pub_safeA hstep (by decide) rfl _, pub_safeA hstep (by decide) rfl _⟩
  -- D_12: the code of this step to its human, or another code and a received message
  · obtain ⟨⟨hlt0, hAg⟩, hlt1, h1⟩ := hp
    by_cases hl : pre.length = pre12.length
    · right
      have he := hstep.conc_eq hstep12 hl 1 (by unfold_rules) (by unfold_rules)
      unfold_rules at he
      obtain ⟨-, hH, -, hm⟩ := he
      exact ⟨hH, (hstep.fresh 0 (by decide)).trans (by rw [hl]; rfl), hm⟩
    · have hx := hin _ _ hlt1 h1
      simp only [safeA_senc, safeA_pair, safeA_m] at hx
      exact .inl ⟨fresh_safeA hstep12 (j := 0) (by decide) hstep (i := 0) (by decide) (.inr (.inl hl)),
        hx.1.1⟩
  -- The trained human returns the code only after receiving this message.
  · obtain ⟨-, hlt, hIn⟩ := hp
    have info := hinv _ _ hlt hIn
    simp (config := {decide := true}) [FInvV, safeA_pair, safeA_m] at info
    rcases info with h | ⟨hH, -, hm⟩
    · exact h.1
    · have hR := act_of_step hstep (a := ⟨"Receive", false,
        [σ ⟨"H", .pub⟩, pub "m", appN sig "m" [σ ⟨"m", .fresh⟩]]⟩) (by unfold_rules)
      rw [hH, hm] at hR
      exact absurd hR (hnoR _)

/-- **Messages sent are safe for the verification code of a `D_12` step**, if its human never
    receives its message. -/
theorem msg_safeV {es : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es)
    {pre12 : List (Entry DFact DFact)} {σ12 : (Rule.model sig D_12.deep).Vars} {hs12 : List Nat}
    (hstep12 : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre12
      (Rule.model sig D_12.deep) σ12 hs12)
    (hnoR : ∀ r, ¬ ActionAt (build es) r (LAction.user
      (⟨"Receive", false, [σ12 ⟨"H", .pub⟩, pub "m", appN sig "m" [σ12 ⟨"m", .fresh⟩]]⟩ : DFact))) :
    ∀ (n : Nat) (m : Bytes), es[n]? = some (.net m) → SafeA pre12.length m := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih => ?_
  intro m hm
  have hmsg : ∀ n' m', n' < n → es[n']? = some (.net m') → SafeA pre12.length m' :=
    fun n' m' h1 h2 => ih n' h1 m' h2
  have hfi := fact_invV hes hstep12 hnoR hmsg
  rcases net_origin hes hm with ⟨pre, s, hpfx, rfl, rfl⟩ | ⟨pre, r, σ, hs, o, ho, hstep, rfl, hpos⟩
  · exact Safe.rand DyLean.bytes_disjoint (secA_fresh hstep12 (j := 0) (by decide)) hpfx
  have hin : ∀ q x, q < pre.length → es[q]? = some (.st (.In x)) → SafeA pre12.length x :=
    fun q x hq hx => Safe.of_in DyLean.trace_disjoint attacker_exact DyLean.bytes_disjoint sig_builtin rfl hes
      (secA_fresh hstep12 (j := 0) (by decide)) hx (fun n' m' h' h'' => hmsg n' m' (by omega) h'')
  have hinv : ∀ q f, q < pre.length → es[q]? = some (.st (.user f)) →
      FInvV pre12.length (σ12 ⟨"H", .pub⟩) (σ12 ⟨"m", .fresh⟩) f :=
    fun q f hq hf => hfi q (by omega) f hf
  suffices hall : ∀ m ∈ r.outs σ (freshVec pre.length r.nFresh), SafeA pre12.length m from
    hall _ (List.getElem_mem ho)
  have hm := hstep.mem
  rule_cases hm
  all_goals try (unfold_rules; done)
  all_goals unfold_rules
  all_goals try simp (config := {decide := true}) [safeA_pair, safeA_m, safeA_pub, safeA_senc, safeA_f,
    safeA_pk]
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
    simp (config := {decide := true}) [FInvV] at i0
    exact ⟨pub_safeA hstep (by decide) rfl _, i0⟩
  -- ChanOut_A: no rule concludes `Out_A`
  · obtain ⟨hlt, h0⟩ := hp
    obtain ⟨pre0, r0, σ0, hs0, c0, hc0, hstep0, hf0, -⟩ := fact_origin hes h0
    have hm0 := hstep0.mem
    rule_cases hm0
    all_goals (have hmem : _ ∈ _ := List.getElem_mem hc0; rw [hf0] at hmem)
    all_goals try (unfold_rules at hmem; done)
    all_goals unfold_rules at hmem
  -- D_14: what the `D_12` step received
  · obtain ⟨-, -, -, -, -, -, q, -, -, -, -, -, -, -, -, hq, hIn⟩ := d14_chain hes hstep
    have hx := hin q _ hq hIn
    simp only [safeA_senc, safeA_pair, safeA_m, safeA_f] at hx
    exact hx
  -- S_10: a received message, its own fresh value, and the fresh values of a `SetupAfterEA` step
  · obtain ⟨⟨hlt0, hAg⟩, hlt1, hIn⟩ := hp
    have hx := hin _ _ hlt1 hIn
    rw [safeA_m] at hx
    obtain ⟨pre0, σ0, hs0, hstep0, -, hrS, hrD⟩ := s10_setup hes hstep
    rw [hrS, hrD]
    exact ⟨⟨hx, fresh_safeA hstep12 (j := 0) (by decide) hstep (i := 0) (by decide) (.inl (by decide))⟩,
      fv_safeA hstep12 (j := 0) (by decide) hstep0 (i := 1) (by decide) (.inl (by decide)),
      fv_safeA hstep12 (j := 0) (by decide) hstep0 (i := 2) (by decide) (.inl (by decide))⟩
  -- The trained human sends a setup message, distinct from every device verification code.
  · obtain ⟨_, _, _, hsetup, -, hm⟩ := h9_setup hes hstep
    rw [hm]
    exact fv_safeA hstep12 (j := 0) (by decide) hsetup (i := 0) (by decide) (.inl (by decide))

/-- **The human of a `D_12` step received its message**, if its verification code arrived from the
    human on the secure channel. -/
theorem vc_recv {es : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es)
    {pre12 : List (Entry DFact DFact)} {σ12 : (Rule.model sig D_12.deep).Vars} {hs12 : List Nat}
    (hstep12 : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre12
      (Rule.model sig D_12.deep) σ12 hs12) {q : Nat} {A : Bytes}
    (hq : es[q]? = some (.st (.user (⟨"In_S", false,
      [σ12 ⟨"H", .pub⟩, A, pub "vc", freshValue pre12.length 32]⟩ : DFact)))) :
    ∃ r, ActionAt (build es) r (LAction.user
      (⟨"Receive", false, [σ12 ⟨"H", .pub⟩, pub "m", appN sig "m" [σ12 ⟨"m", .fresh⟩]]⟩ : DFact)) := by
  refine Classical.byContradiction fun hno => ?_
  have hnoR : ∀ r, ¬ ActionAt (build es) r (LAction.user
      (⟨"Receive", false, [σ12 ⟨"H", .pub⟩, pub "m", appN sig "m" [σ12 ⟨"m", .fresh⟩]]⟩ : DFact)) :=
    fun r hr => hno ⟨r, hr⟩
  have i0 := fact_invV hes hstep12 hnoR (N := q + 1)
    (fun n m _ h => msg_safeV hes hstep12 hnoR n m h) q (by omega) _ hq
  simp (config := {decide := true}) [FInvV] at i0
  exact not_safeA _ i0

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

/-- The encryptions under the key: the server's `senc(<m(y), r2>, k)` (`S_10`), and the device's
    `senc(f(<m(y), r2>), k)` (`D_14`) once `'Human'` received `m(y)`, for random values `y` and `r2`
    that are no secrets. -/
def ProtK (es : List (Entry DFact DFact)) (t0 : Nat) (b : Bytes) : Prop :=
  ∃ y r2, y.view? AppF = none ∧ ¬ SecK t0 y ∧ r2.view? AppF = none ∧ ¬ SecK t0 r2 ∧
    (b = node "senc" [node "pair" [node "m" [y], r2], keyK t0] ∨
      (b = node "senc" [node "f" [node "pair" [node "m" [y], r2]], keyK t0] ∧
        ∃ i, ActionAt (build es) i
          (LAction.user (⟨"Receive", false, [pub "Human", pub "m", appN sig "m" [y]]⟩ : DFact))))

/-- Values that reveal no secret of the `SetupAfterEA` step at `t0`. -/
abbrev SafeK (es : List (Entry DFact DFact)) (t0 : Nat) : Bytes → Prop := Safe (SecK t0) (ProtK es t0)

theorem secK_not_safe {es : List (Entry DFact DFact)} {t0 : Nat} : ∀ b, SecK t0 b → ¬ SafeK es t0 b := by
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

theorem safeK_pub {es : List (Entry DFact DFact)} (t0 : Nat) (a : String) : SafeK es t0 (pub a) :=
  .atom _ (DyLean.bytes_disjoint.app_lit _) (secK_lit _)

theorem safeK_pair {es : List (Entry DFact DFact)} {t0 : Nat} {a b : Bytes} :
    SafeK es t0 (appN sig "pair" [a, b]) ↔ SafeK es t0 a ∧ SafeK es t0 b := by
  rw [appN_of_freeSymN sig (f := "pair") (by decide)]
  exact ⟨Safe.pair, fun ⟨ha, hb⟩ => Safe.node2 _ ha hb⟩

theorem safeK_m {es : List (Entry DFact DFact)} {t0 : Nat} {a : Bytes} :
    SafeK es t0 (appN sig "m" [a]) ↔ SafeK es t0 a := by
  rw [appN_of_freeSymN sig (f := "m") (by decide)]
  refine ⟨fun h => ?_, fun h => .app _ _ (by simpa using h)⟩
  rcases h.node_inv rfl with hargs | hf | ⟨hf, -⟩ | ⟨hf, -⟩ | ⟨hf, -⟩
  · exact hargs _ (by simp)
  all_goals simp at hf

theorem safeK_f {es : List (Entry DFact DFact)} {t0 : Nat} {a : Bytes} :
    SafeK es t0 (appN sig "f" [a]) ↔ SafeK es t0 a := by
  rw [appN_of_freeSymN sig (f := "f") (by decide)]
  refine ⟨fun h => ?_, fun h => .app _ _ (by simpa using h)⟩
  rcases h.node_inv rfl with hargs | hf | ⟨hf, -⟩ | ⟨hf, -⟩ | ⟨hf, -⟩
  · exact hargs _ (by simp)
  all_goals simp at hf

theorem safeK_pk {es : List (Entry DFact DFact)} {t0 : Nat} {a : Bytes} :
    SafeK es t0 (appN sig "pk" [a]) ↔ True := by
  rw [appN_of_freeSymN sig (f := "pk") (by decide)]
  exact ⟨fun _ => trivial, fun _ => .hidden _ _ (by simp)⟩

theorem safeK_senc_of {es : List (Entry DFact DFact)} {t0 : Nat} {a b : Bytes} (ha : SafeK es t0 a)
    (hb : SafeK es t0 b) : SafeK es t0 (appN sig "senc" [a, b]) := by
  rw [appN_of_freeSymN sig (f := "senc") (by decide)]
  exact Safe.node2 _ ha hb

theorem not_secK_of_safe {es : List (Entry DFact DFact)} {t0 : Nat} {y : Bytes} (hv : y.view? AppF = none)
    (h : SafeK es t0 y) : ¬ SecK t0 y := fun hs => not_safe_atom hv hs h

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
      (Rule.model sig SetupAfterEA.deep) σ0 hs0)
    {pre : List (Entry DFact DFact)} {r : Tamarin.Rule DFact DFact} {σ : r.Vars} {hs : List Nat}
    (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre r σ hs) {i : Nat} (hi : i < r.nFresh)
    (hr : r.name ≠ "SetupAfterEA" ∨ pre.length ≠ pre0.length ∨ (i ≠ 1 ∧ i ≠ 2)) :
    SafeK es pre0.length (freshValue (pre.length + i) 32) := by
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
      (Rule.model sig SetupAfterEA.deep) σ0 hs0)
    {pre : List (Entry DFact DFact)} {r : Tamarin.Rule DFact DFact} {σ : r.Vars} {hs : List Nat}
    (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre r σ hs) {i : Nat} (hi : i < r.nFresh)
    (hr : r.name ≠ "SetupAfterEA" ∨ pre.length ≠ pre0.length ∨ (i ≠ 1 ∧ i ≠ 2)) :
    SafeK es pre0.length ((freshVec pre.length r.nFresh)[i]) := by
  rw [hstep.fresh i hi]; exact fv_safeK hstep0 hstep hi hr

/-- The value of a public variable of a step is safe. -/
theorem pub_safeK {es es' pre : List (Entry DFact DFact)} {ru : Tamarin.Semantics.Rule}
    {σ : (Rule.model sig ru).Vars} {hs : List Nat}
    (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre (Rule.model sig ru) σ hs)
    {v : Tamarin.Semantics.Var} (hv : v ∈ ru.varsS) (hpub : v.sort = .pub)
    (t0 : Nat) : SafeK es' t0 (σ v) := by
  have h := pub_of_step hstep hv hpub
  refine .atom _ ?_ ?_
  · cases hv' : (σ v).view? AppF with
    | none => rfl
    | some x => rw [eq_node_of_view hv'] at h; simp [isPub, DyLean.bytes_disjoint.lit_node] at h
  · rintro (he | he | he) <;> rw [he] at h <;>
      simp [isPub, keyK, DyLean.bytes_disjoint.lit_rnd, DyLean.bytes_disjoint.lit_node] at h

/-- A received server encryption `senc(<m(y), r2>, k)`: `y` and `r2` are safe, and the key is safe or
    the key of the `SetupAfterEA` step. -/
theorem senc_in_safeK {es : List (Entry DFact DFact)} {t0 : Nat} {y r2 k : Bytes}
    (hy : y.view? AppF = none) (hr2 : r2.view? AppF = none)
    (h : SafeK es t0 (appN sig "senc" [appN sig "pair" [appN sig "m" [y], r2], k])) :
    SafeK es t0 y ∧ SafeK es t0 r2 ∧ (SafeK es t0 k ∨ k = keyK t0) := by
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
def FInvK (es : List (Entry DFact DFact)) (t0 : Nat) (f : DFact) : Prop :=
  (f.name = "HK" → SafeK es t0 (f.args.getD 2 (pub ""))) ∧
  (f.name = "Out_S" ∨ f.name = "Sec" ∨ f.name = "In_S" → SafeK es t0 (f.args.getD 3 (pub "")))

/-- **The facts' invariant for the secrets of a `SetupAfterEA` step**, while the messages sent are
    safe. -/
theorem fact_invK {es : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es)
    {pre0 : List (Entry DFact DFact)} {σ0 : (Rule.model sig SetupAfterEA.deep).Vars} {hs0 : List Nat}
    (hstep0 : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre0
      (Rule.model sig SetupAfterEA.deep) σ0 hs0)
    {N : Nat} (hmsg : ∀ n m, n < N → es[n]? = some (.net m) → SafeK es pre0.length m) :
    ∀ g, g < N → ∀ f, es[g]? = some (.st (.user f)) → FInvK es pre0.length f := by
  intro g
  induction g using Nat.strongRecOn with
  | _ g ih => ?_
  intro hg f hf
  obtain ⟨pre, r, σ, hs, c, hc, hstep, rfl, hk⟩ := fact_origin hes hf
  suffices hall : ∀ f ∈ r.concs σ (freshVec pre.length r.nFresh), FInvK es pre0.length f from
    hall _ (List.getElem_mem hc)
  have hin : ∀ q x, q < pre.length → es[q]? = some (.st (.In x)) → SafeK es pre0.length x :=
    fun q x hq hx => of_inK secK_not_safe secK_lit hes hx (fun n m hn h' => hmsg n m (by omega) h')
  have hinv : ∀ q f, q < pre.length → es[q]? = some (.st (.user f)) → FInvK es pre0.length f :=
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
  · exact ⟨pub_safeK hstep (by decide) rfl _, pub_safeK hstep (by decide) rfl _,
      pub_safeK hstep (by decide) rfl _,
      fresh_safeK hstep0 hstep (i := 0) (by decide) (.inr (.inr ⟨by decide, by decide⟩)),
      pub_safeK hstep (by decide) rfl _, pub_safeK hstep (by decide) rfl _⟩
  -- D_12: its own code, and the message of the received server encryption
  · obtain ⟨⟨hlt0, hAg⟩, hlt1, h1⟩ := hp
    obtain ⟨hy, -, -⟩ := senc_in_safeK (fresh_view hstep (v := ⟨"m", .fresh⟩) (by decide) rfl)
      (fresh_view hstep (v := ⟨"rS2", .fresh⟩) (by decide) rfl) (hin _ _ hlt1 h1)
    exact ⟨fresh_safeK hstep0 hstep (i := 0) (by decide) (.inl (by decide)), hy⟩
  -- The returned verification code is the first component of the received pair.
  · obtain ⟨-, hlt, hIn⟩ := hp
    have info := hinv _ _ hlt hIn
    simp (config := {decide := true}) [FInvK, safeK_pair, safeK_m] at info
    exact info.1

/-- **Messages sent are safe for the secrets of a `SetupAfterEA` step of `'Human'`.** -/
theorem msg_safeK {es : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es)
    {pre0 : List (Entry DFact DFact)} {σ0 : (Rule.model sig SetupAfterEA.deep).Vars} {hs0 : List Nat}
    (hstep0 : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre0
      (Rule.model sig SetupAfterEA.deep) σ0 hs0)
    (hH0 : σ0 ⟨"H", .pub⟩ = pub "Human") :
    ∀ (n : Nat) (m : Bytes), es[n]? = some (.net m) → SafeK es pre0.length m := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih => ?_
  intro m hm
  have hmsg : ∀ n' m', n' < n → es[n']? = some (.net m') → SafeK es pre0.length m' :=
    fun n' m' h1 h2 => ih n' h1 m' h2
  have hfi := fact_invK hes hstep0 hmsg
  rcases net_origin hes hm with ⟨pre, s, hpfx, rfl, rfl⟩ | ⟨pre, r, σ, hs, o, ho, hstep, rfl, hpos⟩
  · refine .atom _ (DyLean.bytes_disjoint.app_rnd _ _) ?_
    rintro (he | he | he)
    · exact hstep0.fresh_ne_rand (i := 1) (by decide) hpfx he.symm
    · exact hstep0.fresh_ne_rand (i := 2) (by decide) hpfx he.symm
    · have := DyLean.bytes_disjoint.app_rnd pre.length s
      rw [he, keyK, node_view] at this
      cases this
  have hin : ∀ q x, q < pre.length → es[q]? = some (.st (.In x)) → SafeK es pre0.length x :=
    fun q x hq hx => of_inK secK_not_safe secK_lit hes hx (fun n' m' h' h'' => hmsg n' m' (by omega) h'')
  have hinv : ∀ q f, q < pre.length → es[q]? = some (.st (.user f)) → FInvK es pre0.length f :=
    fun q f hq hf => hfi q (by omega) f hf
  suffices hall : ∀ m ∈ r.outs σ (freshVec pre.length r.nFresh), SafeK es pre0.length m from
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
    exact ⟨pub_safeK hstep (by decide) rfl _, i0⟩
  -- ChanOut_A: no rule concludes `Out_A`
  · obtain ⟨hlt, h0⟩ := hp
    obtain ⟨pre1, r1, σ1, hs1, c1, hc1, hstep1, hf1, -⟩ := fact_origin hes h0
    have hm1 := hstep1.mem
    rule_cases hm1
    all_goals (have hmem : _ ∈ _ := List.getElem_mem hc1; rw [hf1] at hmem)
    all_goals try (unfold_rules at hmem; done)
    all_goals unfold_rules at hmem
  -- D_14: under another key, safe values; under the key, `'Human'` received the message (its code
  -- came back from `'Human'`)
  · obtain ⟨⟨hlt0, hAg⟩, hlt1, hInS⟩ := hp
    obtain ⟨pre12, σ12, hs12, pre0', σ0', hs0', q, hstep12, hstep0', hH12, hm12, hvc, hH0', hrS, hrD, hq,
      hIn⟩ := d14_chain hes hstep
    have hmv := fresh_view hstep (v := ⟨"m", .fresh⟩) (by decide) rfl
    have hrv := fresh_view hstep (v := ⟨"rS2", .fresh⟩) (by decide) rfl
    obtain ⟨hy, hr2, hk⟩ := senc_in_safeK hmv hrv (hin q _ hq hIn)
    rcases hk with hk | hk
    · exact safeK_senc_of (safeK_f.2 (safeK_pair.2 ⟨safeK_m.2 hy, hr2⟩)) hk
    · rw [hrS, hrD] at hk
      simp only [keyK, appN_of_freeSymN sig (f := "f") (by decide),
          appN_of_freeSymN sig (f := "pair") (by decide),
        node_eq_node, List.cons.injEq, and_true, true_and] at hk
      have hl := (hstep0'.fresh_unique rule_names_nodup hstep0 (i := 1) (j := 1)
        (by decide) (by decide) hk.1).1
      have he := hstep0'.conc_eq hstep0 hl 0 (by unfold_rules) (by unfold_rules)
      unfold_rules at he
      have hHum : σ ⟨"H", .pub⟩ = pub "Human" := hH0'.symm.trans (he.2.1.trans hH0)
      rw [hvc, ← hH12] at hInS
      obtain ⟨i, hi⟩ := vc_recv hes hstep12 hInS
      rw [hH12, hm12, hHum] at hi
      rw [hrS, hrD, hl]
      simp only [appN_of_freeSymN sig (f := "senc") (by decide), appN_of_freeSymN sig (f := "f") (by decide),
        appN_of_freeSymN sig (f := "pair") (by decide), appN_of_freeSymN sig (f := "m") (by decide)]
      exact .senc _ _ (.inr (.inr rfl)) ⟨_, _, hmv, not_secK_of_safe hmv hy, hrv, not_secK_of_safe hrv hr2,
        .inr ⟨rfl, i, hi⟩⟩
  -- S_10: under the key of the `SetupAfterEA` step, the server's encryption; else safe values
  · obtain ⟨⟨hlt0, hAg⟩, hlt1, hIn⟩ := hp
    have hx := hin _ _ hlt1 hIn
    rw [safeK_m] at hx
    have hmv := fresh_view hstep (v := ⟨"m", .fresh⟩) (by decide) rfl
    have hr := fresh_safeK hstep0 hstep (i := 0) (by decide) (.inl (by decide))
    have hrv := fresh_view_vec hstep (i := 0) (by decide)
    obtain ⟨pre0', σ0', hs0', hstep0', -, hrS, hrD⟩ := s10_setup hes hstep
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
  -- Setup generates the message independently of either secret component of the key.
  · obtain ⟨_, _, _, hsetup, -, hm⟩ := h9_setup hes hstep
    rw [hm]
    exact fv_safeK hstep0 hsetup (i := 0) (by decide) (.inr (.inr ⟨by decide, by decide⟩))

/-! ### The message of a `SetupAfterEA` of `'Human'` reaches the attacker only if `'Human'` sends it -/

/-- What the facts may carry of the fresh value at `t0`, of a `SetupAfterEA` of `'Human'`: only the
    human knows `m(~m)`. -/
def FInvA (t0 : Nat) (f : DFact) : Prop :=
  (f.name = "HK" → SafeA t0 (f.args.getD 2 (pub "")) ∨
      (f.args.getD 0 (pub "") = pub "Human" ∧ f.args.getD 2 (pub "") = appN sig "m" [freshValue t0 32])) ∧
  (f.name = "Out_S" ∨ f.name = "Sec" ∨ f.name = "In_S" → SafeA t0 (f.args.getD 3 (pub "")))

/-- A value that a human sends is safe, unless `'Human'` sends `m(~m)` before `N`. -/
theorem send_safeA {es pre : List (Entry DFact DFact)} {r : Tamarin.Rule DFact DFact} {σ : r.Vars}
    {hs : List Nat} (hstep : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre r σ hs) {t0 N : Nat}
    (hpos : pre.length + r.nFresh < N)
    (hno : ∀ b n, n < N → ¬ ActionAt (build es) n
      (LAction.user (⟨"Send", false, [pub "Human", b, appN sig "m" [freshValue t0 32]]⟩ : DFact)))
    {h l v : Bytes} (ha : ⟨"Send", false, [h, l, v]⟩ ∈ r.actions σ (freshVec pre.length r.nFresh))
    (hv : SafeA t0 v ∨ (h = pub "Human" ∧ v = appN sig "m" [freshValue t0 32])) : SafeA t0 v := by
  rcases hv with hv | ⟨rfl, rfl⟩
  · exact hv
  · exact absurd (act_of_step hstep ha) (hno _ _ hpos)

/-- **The facts' invariant for the fresh value of a `SetupAfterEA` of `'Human'`**, while the
    messages sent are safe and `'Human'` does not send its `m(~m)`. -/
theorem fact_invA {es : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es)
    {pre1 : List (Entry DFact DFact)} {σ1 : (Rule.model sig SetupAfterEA.deep).Vars} {hs1 : List Nat}
    (hstep1 : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre1
      (Rule.model sig SetupAfterEA.deep) σ1 hs1)
    (hH1 : σ1 ⟨"H", .pub⟩ = pub "Human")
    {N : Nat} (hno : ∀ b n, n < N → ¬ ActionAt (build es) n
      (LAction.user (⟨"Send", false, [pub "Human", b, appN sig "m" [freshValue pre1.length 32]]⟩ : DFact)))
    (hmsg : ∀ n m, n < N → es[n]? = some (.net m) → SafeA pre1.length m) :
    ∀ g, g < N → ∀ f, es[g]? = some (.st (.user f)) → FInvA pre1.length f := by
  intro g
  induction g using Nat.strongRecOn with
  | _ g ih => ?_
  intro hg f hf
  obtain ⟨pre, r, σ, hs, c, hc, hstep, rfl, hk⟩ := fact_origin hes hf
  suffices hall : ∀ f ∈ r.concs σ (freshVec pre.length r.nFresh), FInvA pre1.length f from
    hall _ (List.getElem_mem hc)
  have hpos : pre.length + r.nFresh < N := by omega
  have hin : ∀ q x, q < pre.length → es[q]? = some (.st (.In x)) → SafeA pre1.length x :=
    fun q x hq hx => Safe.of_in DyLean.trace_disjoint attacker_exact DyLean.bytes_disjoint sig_builtin rfl hes
      (secA_fresh hstep1 (j := 0) (by decide)) hx (fun n m hn h' => hmsg n m (by omega) h')
  have hinv : ∀ q f, q < pre.length → es[q]? = some (.st (.user f)) → FInvA pre1.length f :=
    fun q f hq hf => ih q (by omega) (by omega) f hf
  have hm := hstep.mem
  rule_cases hm
  all_goals try (unfold_rules; simp (config := {decide := true}) [FInvA]; done)
  all_goals unfold_rules
  all_goals simp (config := {decide := true}) [FInvA, safeA_pair, safeA_m, safeA_pub]
  all_goals have hlen := hstep.checks.1
  all_goals unfold_rules at hlen
  all_goals rcases hs with _ | ⟨g_0, _ | ⟨g_1, _ | ⟨g_2, _ | ⟨g_3, _ | ⟨g_4, hs⟩⟩⟩⟩⟩
  all_goals try (simp at hlen; done)
  all_goals try (simp only [List.length_cons, List.length_nil] at hlen; omega)
  all_goals have hp := hstep.prem
  all_goals unfold_rules at hp
  -- H_fresh: its own fresh value
  · exact .inl (fresh_safeA hstep1 (j := 0) (by decide) hstep (i := 0) (by decide) (.inl (by decide)))
  -- H_receive: a received message
  · obtain ⟨hlt, hIn⟩ := hp
    exact .inl (safeA_pair.1 (hin _ _ hlt hIn)).2
  -- H_send_S: a known value that is not `m(~m)` of `'Human'`
  · obtain ⟨hlt, h0⟩ := hp
    have i0 := hinv _ _ hlt h0
    simp (config := {decide := true}) [FInvA] at i0
    exact send_safeA hstep hpos hno (l := σ ⟨"x.1", .pub⟩) (by unfold_rules) i0
  -- H_receive_S: a received value
  · obtain ⟨hlt, h0⟩ := hp
    have i0 := hinv _ _ hlt h0
    simp (config := {decide := true}) [FInvA] at i0
    exact .inl i0
  -- H_send_S2, H_send_S3, H_send_S4
  · obtain ⟨⟨hlt0, h0⟩, hlt1, h1⟩ := hp
    have i0 := hinv _ _ hlt0 h0
    simp (config := {decide := true}) [FInvA] at i0
    have i1 := hinv _ _ hlt1 h1
    simp (config := {decide := true}) [FInvA] at i1
    exact ⟨send_safeA hstep hpos hno (l := σ ⟨"x.1", .pub⟩) (by unfold_rules) i0,
      send_safeA hstep hpos hno (l := σ ⟨"y.1", .pub⟩) (by unfold_rules) i1⟩
  · obtain ⟨⟨hlt0, h0⟩, ⟨hlt1, h1⟩, hlt2, h2⟩ := hp
    have i0 := hinv _ _ hlt0 h0
    simp (config := {decide := true}) [FInvA] at i0
    have i1 := hinv _ _ hlt1 h1
    simp (config := {decide := true}) [FInvA] at i1
    have i2 := hinv _ _ hlt2 h2
    simp (config := {decide := true}) [FInvA] at i2
    exact ⟨send_safeA hstep hpos hno (l := σ ⟨"x.1", .pub⟩) (by unfold_rules) i0,
      send_safeA hstep hpos hno (l := σ ⟨"y.1", .pub⟩) (by unfold_rules) i1,
      send_safeA hstep hpos hno (l := σ ⟨"z.1", .pub⟩) (by unfold_rules) i2⟩
  · obtain ⟨⟨hlt0, h0⟩, ⟨hlt1, h1⟩, ⟨hlt2, h2⟩, hlt3, h3⟩ := hp
    have i0 := hinv _ _ hlt0 h0
    simp (config := {decide := true}) [FInvA] at i0
    have i1 := hinv _ _ hlt1 h1
    simp (config := {decide := true}) [FInvA] at i1
    have i2 := hinv _ _ hlt2 h2
    simp (config := {decide := true}) [FInvA] at i2
    have i3 := hinv _ _ hlt3 h3
    simp (config := {decide := true}) [FInvA] at i3
    exact ⟨send_safeA hstep hpos hno (l := σ ⟨"x.1", .pub⟩) (by unfold_rules) i0,
      send_safeA hstep hpos hno (l := σ ⟨"y.1", .pub⟩) (by unfold_rules) i1,
      send_safeA hstep hpos hno (l := σ ⟨"z.1", .pub⟩) (by unfold_rules) i2,
      send_safeA hstep hpos hno (l := σ ⟨"w.1", .pub⟩) (by unfold_rules) i3⟩
  -- H_receive_S2, H_receive_S4: received values
  · obtain ⟨hlt, h0⟩ := hp
    have i0 := hinv _ _ hlt h0
    simp (config := {decide := true}) [FInvA, safeA_pair] at i0
    exact ⟨.inl i0.1, .inl i0.2⟩
  · obtain ⟨hlt, h0⟩ := hp
    have i0 := hinv _ _ hlt h0
    simp (config := {decide := true}) [FInvA, safeA_pair] at i0
    exact ⟨.inl i0.1, .inl i0.2.1, .inl i0.2.2.1, .inl i0.2.2.2⟩
  -- ChanOut_S, ChanIn_S: the premise's invariant
  · obtain ⟨hlt, h0⟩ := hp
    have i0 := hinv _ _ hlt h0
    simp (config := {decide := true}) [FInvA] at i0
    exact i0
  · obtain ⟨hlt, h0⟩ := hp
    have i0 := hinv _ _ hlt h0
    simp (config := {decide := true}) [FInvA] at i0
    exact i0
  -- SetupAfterEA: public names, and `m(~m)` of this `SetupAfterEA` (of `'Human'`) or another
  -- fresh value
  · refine ⟨.inl (pub_safeA hstep (by decide) rfl _), .inl (pub_safeA hstep (by decide) rfl _),
      .inl (pub_safeA hstep (by decide) rfl _), ?_, .inl (pub_safeA hstep (by decide) rfl _),
      .inl (pub_safeA hstep (by decide) rfl _)⟩
    by_cases hl : pre.length = pre1.length
    · right
      have he := hstep.conc_eq hstep1 hl 0 (by unfold_rules) (by unfold_rules)
      unfold_rules at he
      exact ⟨he.2.1.trans hH1, (hstep.fresh 0 (by decide)).trans (by rw [hl]; rfl)⟩
    · exact .inl (fresh_safeA hstep1 (j := 0) (by decide) hstep (i := 0) (by decide) (.inr (.inl hl)))
  -- D_12: its own code, and the message of a received encryption
  · obtain ⟨⟨hlt0, hAg⟩, hlt1, h1⟩ := hp
    have hx := hin _ _ hlt1 h1
    simp only [safeA_senc, safeA_pair, safeA_m] at hx
    exact ⟨fresh_safeA hstep1 (j := 0) (by decide) hstep (i := 0) (by decide) (.inl (by decide)), hx.1.1⟩
  -- The returned verification code is the first component of the received pair.
  · obtain ⟨-, hlt, hIn⟩ := hp
    have info := hinv _ _ hlt hIn
    simp (config := {decide := true}) [FInvA, safeA_pair, safeA_m] at info
    exact info.1

/-- **Messages sent before `B` are safe for the fresh value of a `SetupAfterEA` of `'Human'`**, if
    `'Human'` does not send its `m(~m)` before `B`. -/
theorem msg_safeA {es : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es)
    {pre1 : List (Entry DFact DFact)} {σ1 : (Rule.model sig SetupAfterEA.deep).Vars} {hs1 : List Nat}
    (hstep1 : StepAt (List.map (Rule.model deep.sig) deep.rules) es pre1
      (Rule.model sig SetupAfterEA.deep) σ1 hs1)
    (hH1 : σ1 ⟨"H", .pub⟩ = pub "Human")
    {B : Nat} (hno : ∀ b n, n < B → ¬ ActionAt (build es) n
      (LAction.user (⟨"Send", false, [pub "Human", b, appN sig "m" [freshValue pre1.length 32]]⟩ : DFact))) :
    ∀ (n : Nat) (m : Bytes), n < B → es[n]? = some (.net m) → SafeA pre1.length m := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih => ?_
  intro m hn hm
  have hmsg : ∀ n' m', n' < n → es[n']? = some (.net m') → SafeA pre1.length m' :=
    fun n' m' h1 h2 => ih n' h1 m' (by omega) h2
  have hfi := fact_invA hes hstep1 hH1 (N := n) (fun b n' hn' => hno b n' (by omega)) hmsg
  rcases net_origin hes hm with ⟨pre, s, hpfx, rfl, rfl⟩ | ⟨pre, r, σ, hs, o, ho, hstep, rfl, hpos⟩
  · exact Safe.rand DyLean.bytes_disjoint (secA_fresh hstep1 (j := 0) (by decide)) hpfx
  have hin : ∀ q x, q < pre.length → es[q]? = some (.st (.In x)) → SafeA pre1.length x :=
    fun q x hq hx => Safe.of_in DyLean.trace_disjoint attacker_exact DyLean.bytes_disjoint sig_builtin rfl hes
      (secA_fresh hstep1 (j := 0) (by decide)) hx (fun n' m' h' h'' => hmsg n' m' (by omega) h'')
  have hinv : ∀ q f, q < pre.length → es[q]? = some (.st (.user f)) → FInvA pre1.length f :=
    fun q f hq hf => hfi q (by omega) f hf
  suffices hall : ∀ m ∈ r.outs σ (freshVec pre.length r.nFresh), SafeA pre1.length m from
    hall _ (List.getElem_mem ho)
  have hm := hstep.mem
  rule_cases hm
  all_goals try (unfold_rules; done)
  all_goals unfold_rules
  all_goals try simp (config := {decide := true}) [safeA_pair, safeA_m, safeA_pub, safeA_senc, safeA_f,
    safeA_pk]
  all_goals have hlen := hstep.checks.1
  all_goals unfold_rules at hlen
  all_goals rcases hs with _ | ⟨g_0, _ | ⟨g_1, _ | ⟨g_2, _ | ⟨g_3, _ | ⟨g_4, hs⟩⟩⟩⟩⟩
  all_goals try (simp at hlen; done)
  all_goals try (simp only [List.length_cons, List.length_nil] at hlen; omega)
  all_goals have hp := hstep.prem
  all_goals unfold_rules at hp
  -- H_send: a known value that is not `m(~m)` of `'Human'`
  · obtain ⟨hlt, h0⟩ := hp
    have i0 := hinv _ _ hlt h0
    simp (config := {decide := true}) [FInvA] at i0
    exact ⟨pub_safeA hstep (by decide) rfl _,
      send_safeA hstep (by omega) hno (l := σ ⟨"x.1", .pub⟩) (by unfold_rules) i0⟩
  -- ChanOut_A: no rule concludes `Out_A`
  · obtain ⟨hlt, h0⟩ := hp
    obtain ⟨pre0, r0, σ0, hs0, c0, hc0, hstep0, hf0, -⟩ := fact_origin hes h0
    have hm0 := hstep0.mem
    rule_cases hm0
    all_goals (have hmem : _ ∈ _ := List.getElem_mem hc0; rw [hf0] at hmem)
    all_goals try (unfold_rules at hmem; done)
    all_goals unfold_rules at hmem
  -- D_14: what the `D_12` step received
  · obtain ⟨-, -, -, -, -, -, q, -, -, -, -, -, -, -, -, hq, hIn⟩ := d14_chain hes hstep
    have hx := hin q _ hq hIn
    simp only [safeA_senc, safeA_pair, safeA_m, safeA_f] at hx
    exact hx
  -- S_10: a received message, its own fresh value, and `~rS`, `~rD` of a `SetupAfterEA` step
  · obtain ⟨⟨hlt0, hAg⟩, hlt1, hIn⟩ := hp
    have hx := hin _ _ hlt1 hIn
    rw [safeA_m] at hx
    obtain ⟨pre0, σ0, hs0, hstep0, -, hrS, hrD⟩ := s10_setup hes hstep
    rw [hrS, hrD]
    exact ⟨⟨hx, fresh_safeA hstep1 (j := 0) (by decide) hstep (i := 0) (by decide) (.inl (by decide))⟩,
      fv_safeA hstep1 (j := 0) (by decide) hstep0 (i := 1) (by decide) (.inr (.inr (by decide))),
      fv_safeA hstep1 (j := 0) (by decide) hstep0 (i := 2) (by decide) (.inr (.inr (by decide)))⟩
  -- When this is the protected setup's message, this step records the required send.
  · obtain ⟨p, _, _, hsetup, hH, hm⟩ := h9_setup hes hstep
    by_cases hl : p.length = pre1.length
    · have he := hsetup.conc_eq hstep1 hl 0 (by unfold_rules) (by unfold_rules)
      unfold_rules at he
      have hh := hH.symm.trans (he.2.1.trans hH1)
      have ha := act_of_step hstep (a := ⟨"Send", false,
        [σ ⟨"H", .pub⟩, pub "m", appN sig "m" [σ ⟨"m", .fresh⟩]]⟩) (by unfold_rules)
      rw [hh, hm, hl] at ha
      exact absurd ha (hno _ _ (by omega))
    · rw [hm]
      exact fv_safeA hstep1 (j := 0) (by decide) hsetup (i := 0) (by decide) (.inr (.inl hl))

set_option maxHeartbeats 1500000 in
/-- The trained human receives the same message that was assigned at setup. -/
theorem trained_receive_init {es : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es)
    (htrained : ∀ t, ¬ ActionAt (build es) t (LAction.user (⟨"H", false, [pub "Human"]⟩ : DFact)))
    (x : Bytes) (r : Nat)
    (hRecv : ActionAt (build es) r (LAction.user (⟨"Receive", false, [pub "Human", pub "m", appN sig "m" [x]]⟩ : DFact))) :
    ∃ t, ActionAt (build es) t (LAction.user (⟨"InitK", false, [pub "Human", pub "m", appN sig "m" [x]]⟩ : DFact)) := by
  have hd : Tamarin.TraceDisjoint DFact DFact := DyLean.trace_disjoint
  rw [Tamarin.actionAt_build hd es] at hRecv
  obtain ⟨ri, hri, ha⟩ := hRecv
  obtain ⟨pre, r', σ, hs, hstep, -, rfl, hm⟩ := user_action_origin hes hri ha
  have hr := hstep.mem
  rule_cases hr
  all_goals try (unfold_rules at hm; done)
  all_goals unfold_rules at hm
  any_goals
    refine False.elim (htrained (pre.length + _) (act_of_step hstep (a := ⟨"H", false, [pub "Human"]⟩) ?_))
    have hH : pub "Human" = σ ⟨"H", .pub⟩ := by
      repeat' rcases hm with hm | hm
      all_goals exact hm.1
    rw [hH]
    unfold_rules <;> repeat' first | exact List.Mem.head _ | apply List.Mem.tail
    done
  have hlen := hstep.checks.1
  unfold_rules at hlen
  obtain ⟨g, j, rfl⟩ : ∃ g j, hs = [g, j] := by
    match hs, hlen with | [g, j], _ => exact ⟨g, j, rfl⟩
  have hp := hstep.prem
  unfold_rules at hp
  obtain ⟨⟨-, hg⟩, -⟩ := hp
  obtain ⟨p9, r9, σ9, hs9, c, hc, h9, hf, -⟩ := fact_origin hes hg
  have hr := h9.mem
  rule_cases hr
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc; rw [hf] at hmem)
  all_goals try (unfold_rules at hmem; done)
  unfold_rules at hmem
  obtain ⟨hH9, -, -, -, hm9, -, -⟩ := hmem
  obtain ⟨p, σ0, hs0, h0, hH0, hm0⟩ := h9_setup hes h9
  have ha := act_of_step h0 (a := ⟨"InitK", false,
    [σ0 ⟨"H", .pub⟩, pub "m", appN sig "m" [(freshVec p.length 3)[0]]]⟩) (by
      exact List.getElem_mem (n := 6) (l := (Rule.model sig SetupAfterEA.deep).actions σ0
        (freshVec p.length _)) (by exact Nat.lt_of_succ_le (by decide : 7 ≤ 10)))
  have hfr : (freshVec p.length 3)[0] = freshValue p.length 32 := h0.fresh 0 (by decide)
  rw [hfr, ← hm0, ← hm9, ← hm.2, hH0, ← hH9, ← hm.1] at ha
  exact ⟨_, ha⟩

/-- The protocol authenticates commits whenever the human receives only initialized messages
    bearing the comparison label. Both human configurations establish this premise. -/
theorem authentication_of_receive_init {es : List (Entry DFact DFact)}
    (hes : ReachableE (List.map (Rule.model deep.sig) deep.rules) es)
    (hIC : ∀ (x : Bytes) (s r : Nat),
      ActionAt (build es) s (LAction.user (⟨"Rule3", false, [pub "Human", pub "ICompare", pub "m"]⟩ : DFact)) →
      ActionAt (build es) r (LAction.user (⟨"Receive", false, [pub "Human", pub "m", appN sig "m" [x]]⟩ : DFact)) →
      ∃ t, ActionAt (build es) t (LAction.user (⟨"InitK", false, [pub "Human", pub "m", appN sig "m" [x]]⟩ : DFact))) :
    ∀ (S m : Bytes) (k : Nat), ActionAt (build es) k (LAction.user (⟨"Commit", false, [S, pub "Human", m]⟩ : DFact)) →
      ∃ (label : Bytes) (i : Nat), ActionAt (build es) i (LAction.user (⟨"Send", false, [pub "Human", label, m]⟩ : DFact)) ∧ i < k := by
  have hd : Tamarin.TraceDisjoint DFact DFact := DyLean.trace_disjoint
  intro S m k hact
  -- `Commit(S, 'Human', m)` is logged by `S_16`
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
  -- `AgSt_S11` comes from `S_10`, whose state comes from a `SetupAfterEA` of `'Human'`
  obtain ⟨pre2, r2, σ2, hs2, c2, hc2, hstep2, hf2, hk2⟩ := fact_origin hes hAg6
  have hm2 := hstep2.mem
  rule_cases hm2
  all_goals (have hmem : _ ∈ _ := List.getElem_mem hc2; rw [hf2] at hmem)
  all_goals try (unfold_rules at hmem; done)
  all_goals unfold_rules at hmem
  obtain ⟨-, -, hH2, -, -, hrS2, hrD2, hm2', -⟩ := hmem
  obtain ⟨pre0, σ0, hs0, hstep0, hH0, hrS0, hrD0⟩ := s10_setup hes hstep2
  have hHum0 : σ0 ⟨"H", .pub⟩ = pub "Human" := hH0.trans (hH2.symm.trans hact6.2.1.symm)
  -- 1. `'Human'` received `m`: the server's input is the device's encryption under the key
  have hR : ∃ r, ActionAt (build es) r
      (LAction.user (⟨"Receive", false, [pub "Human", pub "m", appN sig "m" [σ6 ⟨"m",
          .fresh⟩]]⟩ : DFact)) := by
    have hx := of_inK (Sec := SecK pre0.length) (Prot := ProtK es pre0.length) secK_not_safe secK_lit hes
      hIn6 (fun n m _ h => msg_safeK hes hstep0 hHum0 n m h)
    rw [hrS2, hrD2, hrS0, hrD0] at hx
    simp only [appN_of_freeSymN sig (f := "senc") (by decide), appN_of_freeSymN sig (f := "f") (by decide),
      appN_of_freeSymN sig (f := "pair") (by decide), appN_of_freeSymN sig (f := "m") (by decide)] at hx
    rcases hx.node_inv rfl with hargs | hf | ⟨-, m', k', he, -, y, r2, -, -, -, -, hP⟩ | ⟨hf, -⟩ | ⟨hf, -⟩
    · exact absurd (hargs (keyK pre0.length) (by simp [keyK])) (secK_not_safe _ (.inr (.inr rfl)))
    · simp at hf
    · simp only [List.cons.injEq, and_true] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases hP with hb | ⟨hb, i, hi⟩
      · simp [node_eq_node] at hb
      · simp only [node_eq_node, List.cons.injEq, and_true, true_and] at hb
        rw [← hb.1.1] at hi
        exact ⟨i, hi⟩
    all_goals simp at hf
  obtain ⟨r, hRecv⟩ := hR
  -- 2. so `InitK('Human', 'm', m)` (ICompare): `m` is the message `m(~m)` of a `SetupAfterEA` of
  -- `'Human'`
  have hRule3 := act_of_step hstep0 (a := ⟨"Rule3", false, [σ0 ⟨"H", .pub⟩, pub "ICompare", pub "m"]⟩)
    (by unfold_rules)
  rw [hHum0] at hRule3
  obtain ⟨n1, hInit⟩ := hIC _ _ _ hRule3 hRecv
  rw [actionAt_build hd] at hInit
  obtain ⟨ri1, hri1, ha1⟩ := hInit
  obtain ⟨pre1, r1, σ1, hs1, hstep1, -, rfl, hact1⟩ := user_action_origin hes hri1 ha1
  have hm1 := hstep1.mem
  rule_cases hm1
  all_goals try (unfold_rules at hact1; done)
  unfold_rules at hact1
  obtain ⟨hH1, hm1'⟩ := hact1
  have hfv : σ6 ⟨"m", .fresh⟩ = freshValue pre1.length 32 := hm1'.trans (hstep1.fresh 0 (by decide))
  -- 3. the attacker knew that `m(~m)` at the `In` of `S_10`: `'Human'` sent it before
  have hlen2 := hstep2.checks.1
  unfold_rules at hlen2
  obtain ⟨g2_0, g2_1, rfl⟩ : ∃ g2_0 g2_1, hs2 = [g2_0, g2_1] := by
    match hs2, hlen2 with | [g2_0, g2_1], _ => exact ⟨g2_0, g2_1, rfl⟩
  have hp2 := hstep2.prem
  unfold_rules at hp2
  obtain ⟨-, hlt2, hIn2⟩ := hp2
  refine Classical.byContradiction fun hno => ?_
  have hnoS : ∀ b n, n < g2_1 → ¬ ActionAt (build es) n
      (LAction.user (⟨"Send", false, [pub "Human", b,
          appN sig "m" [freshValue pre1.length 32]]⟩ : DFact)) := by
    intro b n hn ha
    refine hno ⟨b, n, ?_, ?_⟩
    · rw [hact6.2.2, hfv]; exact ha
    · have : (Rule.model sig S_16.deep).nFresh = 0 := by decide
      omega
  have hsafe : SafeA pre1.length (appN sig "m" [σ2 ⟨"m", .fresh⟩]) :=
    Safe.of_in DyLean.trace_disjoint attacker_exact DyLean.bytes_disjoint sig_builtin rfl hes
      (secA_fresh hstep1 (j := 0) (by decide)) hIn2
      (fun n m hn h => msg_safeA hes hstep1 hH1.symm hnoS n m hn h)
  rw [safeA_m, ← hm2', hfv] at hsafe
  exact not_safeA _ hsafe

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
  obtain ⟨-, -, -, -, -, hIC, -, -, -, -⟩ := hres'
  simp (config := {decide := true}) [Theory.formula, Formula.dsl, ICompare.deep,
    updTime, updEnv, Term.ev] at hIC
  simp (config := {decide := true}) [Formula.dsl, updTime, updEnv, Term.ev, DyLean.theoryData]
  exact authentication_of_receive_init hes (fun x s r => hIC _ _ _ _)

/-- **`message_authentication`**: the model's proof, carried over by `semantics_iff`. -/
theorem message_authentication_proof : message_authentication :=
  (DyLean.semantics_iff _ (by simp [DyLean.theoryData, deep]) (by decide +kernel)).2 message_authentication_model

end MPAuth_VC_ruleBased
