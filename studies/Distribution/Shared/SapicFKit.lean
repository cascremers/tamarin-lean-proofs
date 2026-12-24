/-
  Helpers for the proofs of the SAPIC feature tests (`Distribution/examples/sapic/fast/`; design
  document §14 item 31, D99).

  A SAPIC theory is Tamarin's translation of its processes into multiset rewriting rules: a state
  fact `State_p(…)` per process position `p`, consumed by the rule of the next step. The lemmas of
  the feature tests follow from where an action is logged (which rule, and what that step
  consumed), from linearity (a `State_` fact is consumed once, so of two branches of a `+` only one
  runs), and from the restrictions (`single_session`, the progress restrictions, `reliable`, the
  `Restr_…` restrictions of `if` and `let`). These helpers state that reasoning on the entries `es`
  that build a reachable trace (`build_of_reachable`), with Tamarin's timepoint of a step at the
  position of its event, `pre.length + r.nFresh`:

  * `act_step`: an action at `i` is logged by a step of a rule of the theory whose event is at `i`;
  * `step_act`: a step's actions are logged at its event (`step_act hd h k rfl` for action `k` of
    a concrete rule);
  * `step_prem`: premise `k` of a step is stored before it, and if it is linear, the step
    consumes its handle;
  * `same_step_consume`: two steps that consume the same linear handle are one step (same
    position, same rule);
  * `same_step_pos`: two steps whose events are at the same position are one step;
  * `rule_event`: an event that names a rule of the theory is a step of that rule;
  * `build_at_st`, `stored_prefix`: stored entries of `es` in `build es`, and on its prefixes (for
    `stored_inv` and labels that read stored facts);
  * `prem_k`: the invariant of premise `k` in a rule obligation (`prem_k hprems k rfl`);
  * `rule_cases mem_rules h.mem at ha`: a case split over the rule of a step, closing the cases
    where `simp` refutes `ha` (with the rules declared `local simp`).

  `#sapicf_origin_kit` elaborates the theory's origin kit (D82) like `#tamarin_origin_kit`, but
  repairs the names of the uniqueness lemmas of rules whose fresh variable has a dot (SAPIC's `n.1`:
  the kit's text has `R.«unique_«n.1»»`, which does not parse, for `R.«unique_n.1»`) and skips a
  lemma whose text still does not parse.
-/
import TamarinDyLean.Traces.Origin
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.TraceInvP

set_option autoImplicit false

set_option linter.unusedSectionVars false

namespace Tamarin.SapicF

open DY

variable [Bytes.Def] [Bytes.Has Random.BytesPart.Functor]
variable {F A : Type} [DecidableEq F]
variable [ExecTrace.Def]
variable [ExecTrace.Has Network.TracePart.Exec] [ExecTrace.Has Random.TracePart.Exec]
variable [ExecTrace.Has (PersistentGlobalState.State.TracePart.Exec (LFact F))]
variable [ExecTrace.Has (ProtocolEvent.TracePart.Exec (RuleInstance A))]
variable [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]
variable {rules : List (Rule F A)} {es : List (Entry F A)}

/-- **An action is logged by a rule step**: `a @ i` on `build es` is an action of a successful step
    of a rule of the theory, whose event is at `i`. -/
theorem act_step (hd : TraceDisjoint F A) (hes : ReachableE rules es) {i : Nat} {a : A}
    (h : ActionAt (build es) i (LAction.user a)) :
    ∃ (pre : List (Entry F A)) (r : Rule F A) (σ : r.Vars) (hs : List Nat),
      StepAt rules es pre r σ hs ∧ i = pre.length + r.nFresh ∧
        a ∈ r.actions σ (freshVec pre.length r.nFresh) := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es i _).1 h
  obtain ⟨pre, r, σ, hs, hstep, hpos, -, hact⟩ := user_action_origin hes hri hmem
  exact ⟨pre, r, σ, hs, hstep, hpos, hact⟩

section StepAt

variable {pre : List (Entry F A)} {r : Rule F A} {σ : r.Vars} {hs : List Nat}

/-- **A step's actions are logged at its event.** -/
theorem step_act' (hd : TraceDisjoint F A) (h : StepAt rules es pre r σ hs) {a : A}
    (ha : a ∈ r.actions σ (freshVec pre.length r.nFresh)) :
    ActionAt (build es) (pre.length + r.nFresh) (LAction.user a) :=
  (actionAt_build hd es _ _).2 ⟨_, h.event, by simp [Rule.instAt, mkInstance, ha]⟩

/-- **A step's action `k` is logged at its event** (for a concrete rule, `step_act hd h k rfl`). -/
theorem step_act (hd : TraceDisjoint F A) (h : StepAt rules es pre r σ hs) (k : Nat) {a : A}
    (ha : (r.actions σ (freshVec pre.length r.nFresh))[k]? = some a) :
    ActionAt (build es) (pre.length + r.nFresh) (LAction.user a) :=
  step_act' hd h (List.mem_of_getElem? ha)

/-- **Premise `k` of a step** is stored at a handle `u` before the step; if the premise is linear,
    the step consumes `u`. -/
theorem step_prem (h : StepAt rules es pre r σ hs) (k : Nat) {p : Prem F}
    (hp : (r.prems σ (freshVec pre.length r.nFresh))[k]? = some p) :
    ∃ u, u < pre.length ∧ es[u]? = some (.st p.fact) ∧
      (p.isLinear = true → u ∈ (r.instAt σ hs pre.length).linear) := by
  have hlen : hs.length = (r.prems σ (freshVec pre.length r.nFresh)).length := h.checks.1
  have hk : k < hs.length := by
    rw [hlen]; exact (List.getElem?_eq_some_iff.1 hp).1
  obtain ⟨u, hu⟩ : ∃ u, hs[k]? = some u := ⟨hs[k], List.getElem?_eq_getElem hk⟩
  have hz : (p, u) ∈ (r.prems σ (freshVec pre.length r.nFresh)).zip hs := by
    rw [List.mem_iff_getElem?]
    exact ⟨k, by simp [List.getElem?_zip_eq_some, hp, hu]⟩
  obtain ⟨hlt, hst⟩ := h.prem _ hz
  refine ⟨u, hlt, hst, fun hl => ?_⟩
  simp only [Rule.instAt, mkInstance, List.mem_map, List.mem_filter]
  exact ⟨(p, u), ⟨hz, hl⟩, rfl⟩

/-- **Two steps whose events are at the same position are one step**, if the rules have distinct
    names. -/
theorem same_step_pos (hnames : (rules.map Rule.name).Nodup)
    {p2 : List (Entry F A)} {r2 : Rule F A} {σ2 : r2.Vars} {hs2 : List Nat}
    (h1 : StepAt rules es pre r σ hs) (h2 : StepAt rules es p2 r2 σ2 hs2)
    (hpos : pre.length + r.nFresh = p2.length + r2.nFresh) : pre.length = p2.length ∧ r = r2 := by
  have e1 := h1.event
  rw [hpos, h2.event] at e1
  simp only [Option.some.injEq, Entry.ev.injEq] at e1
  have hname : r2.name = r.name := congrArg RuleInstance.rule e1
  obtain rfl := eq_of_nodup_map hnames h2.mem h1.mem hname
  exact ⟨by omega, rfl⟩

/-- **Two steps that consume the same linear handle are one step** (Tamarin's linear facts), if
    the rules have distinct names. -/
theorem same_step_consume (hnames : (rules.map Rule.name).Nodup) (hl : LinearE es)
    {p2 : List (Entry F A)} {r2 : Rule F A} {σ2 : r2.Vars} {hs2 : List Nat}
    (h1 : StepAt rules es pre r σ hs) (h2 : StepAt rules es p2 r2 σ2 hs2) {u : Nat}
    (hu1 : u ∈ (r.instAt σ hs pre.length).linear) (hu2 : u ∈ (r2.instAt σ2 hs2 p2.length).linear) :
    pre.length = p2.length ∧ r = r2 := by
  obtain ⟨k1, hk1⟩ := List.mem_iff_getElem?.1 hu1
  obtain ⟨k2, hk2⟩ := List.mem_iff_getElem?.1 hu2
  obtain ⟨hpos, -⟩ := hl _ _ k1 k2 u _ _ h1.event h2.event hk1 hk2
  exact same_step_pos hnames h1 h2 hpos

end StepAt

/-- **An event of a named rule is a step of that rule**: the event at `i` names rule `r` of the
    theory (not `isend`). -/
theorem rule_event (hes : ReachableE rules es) (hnames : (rules.map Rule.name).Nodup) {i : Nat}
    {ri : RuleInstance A} (hi : es[i]? = some (.ev ri)) {r : Rule F A} (hr : r ∈ rules)
    (hname : ri.rule = r.name) (hne : r.name ≠ "isend") :
    ∃ (pre : List (Entry F A)) (σ : r.Vars) (hs : List Nat),
      StepAt rules es pre r σ hs ∧ i = pre.length + r.nFresh ∧ ri = r.instAt σ hs pre.length := by
  rcases ev_origin hes hi with ⟨pre, r', σ, hs, hstep, hpos, rfl⟩ | ⟨pre, m, -, -, rfl, -, -⟩
  · obtain rfl := eq_of_nodup_map hnames hstep.mem hr hname
    exact ⟨pre, σ, hs, hstep, hpos, rfl⟩
  · exact absurd hname.symm hne

/-- A stored entry of `es` is stored in `build es`. -/
theorem build_at_st (hd : TraceDisjoint F A) {i : Nat} {f : LFact F} (h : es[i]? = some (.st f)) :
    ((build es).at? i : Option (StE F)) = some ⟨f⟩ := by
  rw [at?_build_st hd, h]; rfl

/-- A fact stored on a prefix `tr.prefix n` is stored in `tr` before `n`. -/
theorem stored_prefix {tr : ExecTrace} {n : Nat} {f : F} (h : Stored (tr.prefix n) f) :
    ∃ s, s < n ∧ (tr.at? s : Option (StE F)) = some ⟨LFact.user f⟩ := by
  obtain ⟨s, hs⟩ := h
  have hlt : s < (tr.prefix n).length := by
    rcases Nat.lt_or_ge s (tr.prefix n).length with hl | hl
    · exact hl
    · rw [at?_ge_length hl] at hs; cases hs
  have hle := Trace.prefix_le tr n
  refine ⟨s, ?_, by rw [at?_of_le' hle hlt]; exact hs⟩
  have := Trace.length_prefix tr n
  omega

/-- **Element `k` of a list with a property**: for the premises of a rule obligation,
    `prem_k hprems k rfl` is the invariant of premise `k` of a concrete rule. -/
theorem prem_k {α : Type} {P : α → Prop} {l : List α} (h : ∀ p ∈ l, P p) (k : Nat) {a : α}
    (ha : l[k]? = some a) : P a :=
  h a (List.mem_of_getElem? ha)

open Lean Elab Command in
/-- The syntax `stx` with every node at the position of `ref`. -/
private partial def atRef (ref : Syntax) : Syntax → Syntax
  | .node _ k args => .node (SourceInfo.fromRef ref) k (args.map (atRef ref))
  | .atom _ v => .atom (SourceInfo.fromRef ref) v
  | .ident _ raw n pre => .ident (SourceInfo.fromRef ref) raw n pre
  | .missing => .missing

open Lean Elab Command in
/-- `#tamarin_origin_kit`, with the names of the uniqueness lemmas repaired for variables with a dot
    (see the module comment); a lemma whose text does not parse is skipped. -/
elab "#sapicf_origin_kit" : command => do
  let ref ← getRef
  let env ← getEnv
  let cs := (← getCurrNamespace).components
  let some ci := (List.range cs.length).reverse.findSome? fun k =>
      env.find? ((cs.take (k + 1)).foldl (· ++ ·) .anonymous ++ `originKit)
    | throwError "`originKit` not found: call `#sapicf_origin_kit` in the namespace of a theory"
  let some (.lit (.strVal text)) := ci.value?
    | throwError "`originKit` is not a string literal"
  for c in text.splitOn "\n\n/- ruleKit -/\n\n" do
    if c.all Char.isWhitespace then continue
    let c := (c.replace "«unique_«" "«unique_").replace "»»" "»"
    match Parser.runParserCategory (← getEnv) `command ("open DY Tamarin in\n" ++ c) "<originKit>" with
    | .error _ => pure ()
    | .ok stx => withRef ref <| elabCommand (atRef ref stx)

end Tamarin.SapicF

set_option hygiene false in
/-- **A case split over the rule of a step**: `rule_cases mem_rules h.mem at ha` substitutes each
    rule of the theory for the step's rule, and closes the cases where `simp` refutes `ha` (an
    action of the rule, say; the proof file declares the rules `local simp`). -/
macro "rule_cases " hm:term " at " ha:ident : tactic => `(tactic| (
  have hcases := $hm
  repeat' (first | (rcases hcases with rfl | hcases) | subst hcases)
  all_goals (first | (simp at $ha:ident; done) | skip)))
