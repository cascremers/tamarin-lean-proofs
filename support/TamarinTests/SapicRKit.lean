/-
  Helpers for the proofs of the SAPIC lemmas (design document §14 item 31, §16): the step of a
  logged action, and the actions of a step.

  A SAPIC theory is Tamarin's translation of its processes: one rule per process position, which
  consumes the linear state fact `State_…` of its position and stores that of the next one. The
  proofs follow a process backwards from an event (the step of the event's rule, then the step
  that stored the state fact it consumed, …; `#tamarin_origin_kit`), and use the restrictions of
  the store (`set_in`, `set_notin`), the locks (`locking_k`) and `single_session` on the actions
  of those steps (`act_of_step`). These lemmas are generic in the theory.
-/
import TamarinDyLean.Traces.Origin
import TamarinDyLean.ProtocolProofs.ProofSetup

set_option autoImplicit false

set_option linter.unusedSectionVars false

namespace Tamarin.SapicR

open DY Tamarin

variable [Bytes.Def] [Bytes.Has Random.BytesPart.Functor]
variable {F A : Type} [DecidableEq F]
variable [ExecTrace.Def]
variable [ExecTrace.Has Network.TracePart.Exec] [ExecTrace.Has Random.TracePart.Exec]
variable [ExecTrace.Has (PersistentGlobalState.State.TracePart.Exec (LFact F))]
variable [ExecTrace.Has (ProtocolEvent.TracePart.Exec (RuleInstance A))]
variable [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]
variable {rules : List (Rule F A)} {es : List (Entry F A)}

/-- **The actions of a step are logged at its event**, position `pre.length + nFresh`. -/
theorem act_of_step (hd : TraceDisjoint F A) {r : Rule F A} {pre : List (Entry F A)} {σ : r.Vars}
    {hs : List Nat} (hstep : StepAt rules es pre r σ hs) {a : A}
    (ha : a ∈ r.actions σ (freshVec pre.length r.nFresh)) :
    ActionAt (build es) (pre.length + r.nFresh) (LAction.user a) :=
  (actionAt_build hd es _ _).2 ⟨_, hstep.event, by
    simp only [Rule.instAt, mkInstance, List.mem_map, LAction.user.injEq]; exact ⟨a, ha, rfl⟩⟩

/-- An action logged at a step's event is one of the step's actions. -/
theorem act_in_inst (hd : TraceDisjoint F A) {r : Rule F A} {pre : List (Entry F A)} {σ : r.Vars}
    {hs : List Nat} (hstep : StepAt rules es pre r σ hs) {a : A}
    (h : ActionAt (build es) (pre.length + r.nFresh) (LAction.user a)) :
    a ∈ r.actions σ (freshVec pre.length r.nFresh) := by
  obtain ⟨ri, hri, hm⟩ := (actionAt_build hd es _ _).1 h
  rw [hstep.event] at hri
  simp only [Option.some.injEq, Entry.ev.injEq] at hri
  subst hri
  simp only [Rule.instAt, mkInstance, List.mem_map, LAction.user.injEq] at hm
  obtain ⟨b, hb, rfl⟩ := hm
  exact hb

/-- **The step of a logged action**: a step of a rule with that action, whose event is at `j`. -/
theorem step_of (hd : TraceDisjoint F A) (hes : ReachableE rules es) {j : Nat} {a : A}
    (hj : ActionAt (build es) j (LAction.user a)) :
    ∃ pre r σ hs, StepAt rules es pre r σ hs ∧ j = pre.length + r.nFresh ∧
      a ∈ r.actions σ (freshVec pre.length r.nFresh) := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es j _).1 hj
  obtain ⟨pre, r, σ, hs, hstep, hj, -, hact⟩ := user_action_origin hes hri hmem
  exact ⟨pre, r, σ, hs, hstep, hj, hact⟩

/-- Two steps whose events are at the same position are one step: the same rule (if the rules have
    distinct names), and the same prefix length. -/
theorem same_event (hnames : (rules.map Rule.name).Nodup) {r r' : Rule F A}
    {pre pre' : List (Entry F A)} {σ : r.Vars} {σ' : r'.Vars} {hs hs' : List Nat}
    (h : StepAt rules es pre r σ hs) (h' : StepAt rules es pre' r' σ' hs')
    (he : pre.length + r.nFresh = pre'.length + r'.nFresh) : r = r' ∧ pre.length = pre'.length := by
  have e := h.event
  rw [he, h'.event] at e
  simp only [Option.some.injEq, Entry.ev.injEq] at e
  have hname : r'.name = r.name := congrArg RuleInstance.rule e
  obtain rfl := eq_of_nodup_map (f := Rule.name) hnames h'.mem h.mem hname
  exact ⟨rfl, by omega⟩

/-- **Premise 0 of a step, if linear**: the handle the step consumes, where the fact is stored
    (before the step). -/
theorem prem0_linear {r : Rule F A} {pre : List (Entry F A)} {σ : r.Vars} {hs : List Nat}
    (h : StepAt rules es pre r σ hs) {f : LFact F} {rest : List (Prem F)}
    (hp : r.prems σ (freshVec pre.length r.nFresh) = .linear f :: rest) :
    ∃ u, u < pre.length ∧ es[u]? = some (.st f) ∧ (r.instAt σ hs pre.length).linear[0]? = some u := by
  have hlen := h.checks.1
  rw [hp] at hlen
  match hs, hlen with
  | u :: hs', _ =>
    obtain ⟨h1, h2⟩ := h.prem (.linear f, u) (by rw [hp]; simp)
    refine ⟨u, h1, h2, ?_⟩
    simp [Rule.instAt, mkInstance, hp, Prem.isLinear]

/-- **Premise 0 of a step** (linear or persistent): where the fact is stored, before the step. -/
theorem prem0_stored {r : Rule F A} {pre : List (Entry F A)} {σ : r.Vars} {hs : List Nat}
    (h : StepAt rules es pre r σ hs) {q : Prem F} {rest : List (Prem F)}
    (hp : r.prems σ (freshVec pre.length r.nFresh) = q :: rest) :
    ∃ u, u < pre.length ∧ es[u]? = some (.st q.fact) := by
  have hlen := h.checks.1
  rw [hp] at hlen
  match hs, hlen with
  | u :: hs', _ =>
    obtain ⟨h1, h2⟩ := h.prem (q, u) (by rw [hp]; simp)
    exact ⟨u, h1, h2⟩

/-- **Premise 1 of a step, if premises 0 and 1 are linear**: the handle the step consumes, where the
    fact is stored (before the step). -/
theorem prem1_linear {r : Rule F A} {pre : List (Entry F A)} {σ : r.Vars} {hs : List Nat}
    (h : StepAt rules es pre r σ hs) {f0 f1 : LFact F} {rest : List (Prem F)}
    (hp : r.prems σ (freshVec pre.length r.nFresh) = .linear f0 :: .linear f1 :: rest) :
    ∃ u, u < pre.length ∧ es[u]? = some (.st f1) ∧ (r.instAt σ hs pre.length).linear[1]? = some u := by
  have hlen := h.checks.1
  rw [hp] at hlen
  match hs, hlen with
  | u0 :: u :: hs', _ =>
    obtain ⟨h1, h2⟩ := h.prem (.linear f1, u) (by rw [hp]; simp)
    refine ⟨u, h1, h2, ?_⟩
    simp [Rule.instAt, mkInstance, hp, Prem.isLinear]

/-- **A linear fact is consumed once**: two steps that consume the same handle (at linear premises
    `k` and `k'`) have their events at the same position. -/
theorem consumed_once (hl : LinearE es) {r r' : Rule F A} {pre pre' : List (Entry F A)} {σ : r.Vars}
    {σ' : r'.Vars} {hs hs' : List Nat} (h : StepAt rules es pre r σ hs) (h' : StepAt rules es pre' r' σ' hs')
    {k k' u : Nat} (hk : (r.instAt σ hs pre.length).linear[k]? = some u)
    (hk' : (r'.instAt σ' hs' pre'.length).linear[k']? = some u) :
    pre.length + r.nFresh = pre'.length + r'.nFresh :=
  (hl _ _ _ _ _ _ _ h.event h'.event hk hk').1

/-- **Premise `k` of a step**: the handle and where the fact is stored (before the step). -/
theorem premK {r : Rule F A} {pre : List (Entry F A)} {σ : r.Vars} {hs : List Nat}
    (h : StepAt rules es pre r σ hs) (k : Nat) {q : Prem F}
    (hp : (r.prems σ (freshVec pre.length r.nFresh))[k]? = some q) :
    ∃ u, hs[k]? = some u ∧ u < pre.length ∧ es[u]? = some (.st q.fact) := by
  have hlen := h.checks.1
  have hk : k < hs.length := by rw [hlen]; exact (List.getElem?_eq_some_iff.1 hp).1
  obtain ⟨hk', hq⟩ := List.getElem?_eq_some_iff.1 hp
  refine ⟨hs[k], by simp, ?_⟩
  exact h.prem (q, hs[k]) (List.mem_iff_getElem?.2 ⟨k, by
    rw [List.getElem?_zip_eq_some]; exact ⟨hp, by simp⟩⟩)

/-- The event of the step that stored a premise (at `a + 1 + c`, `hu`) comes before that of the
    step `h` that consumes it. -/
theorem back_lt {r : Rule F A} {pre : List (Entry F A)} {σ : r.Vars} {hs : List Nat}
    (_h : StepAt rules es pre r σ hs) {a c : Nat} (hu : a + 1 + c < pre.length) : a < pre.length + r.nFresh := by
  omega

/-- **Fresh values of steps of different rules differ** (if the rules have distinct names): e.g.
    the cells `new s` of two processes. -/
theorem fresh_ne' (hnames : (rules.map Rule.name).Nodup) {r r' : Rule F A} {pre pre' : List (Entry F A)}
    {σ : r.Vars} {σ' : r'.Vars} {hs hs' : List Nat}
    (h : StepAt rules es pre r σ hs) (h' : StepAt rules es pre' r' σ' hs') (hne : r.name ≠ r'.name)
    {i j : Nat} (hi : i < r.nFresh) (hj : j < r'.nFresh) :
    (freshVec pre.length r.nFresh)[i] ≠ (freshVec pre'.length r'.nFresh)[j] := by
  rw [freshVec_get _ _ i hi, freshVec_get _ _ j hj]
  exact h.fresh_ne hnames h' hi hj hne

/-- All steps of rule `r` in `es` are one step (a rule of a process without replication, under
    `single_session`). -/
def Once (rules : List (Rule F A)) (es : List (Entry F A)) (r : Rule F A) : Prop :=
  ∀ {p p' : List (Entry F A)} {σ σ' : r.Vars} {hs hs' : List Nat},
    StepAt rules es p r σ hs → StepAt rules es p' r σ' hs' → p.length = p'.length

/-- **A rule whose action is logged at most once happens once**, e.g. `Init` under
    `single_session`. -/
theorem once_of_act (hd : TraceDisjoint F A) {r : Rule F A} {a : A}
    (ha : ∀ σ fr, a ∈ r.actions σ fr)
    (h1 : ∀ i j, ActionAt (build es) i (LAction.user a) → ActionAt (build es) j (LAction.user a) → i = j) :
    Once rules es r := by
  intro p p' σ σ' hs hs' hp hp'
  have := h1 _ _ (act_of_step hd hp (ha _ _)) (act_of_step hd hp' (ha _ _))
  omega

/-- **The next step of a process position happens once if the previous one does**: the step
    consumes (premise 0, linear) the conclusion `c` of the previous rule's step. -/
theorem Once.next (hl : LinearE es) {r r' : Rule F A} (h' : Once rules es r') {c : Nat}
    (hprev : ∀ {p : List (Entry F A)} {σ : r.Vars} {hs : List Nat}, StepAt rules es p r σ hs →
      ∃ u p' σ' hs', (r.instAt σ hs p.length).linear[0]? = some u ∧
        StepAt rules es p' r' σ' hs' ∧ u = p'.length + r'.nFresh + 1 + c) :
    Once rules es r := by
  intro p p' σ σ' hs hs' h1 h2
  obtain ⟨u1, q1, τ1, ks1, hl1, hq1, rfl⟩ := hprev h1
  obtain ⟨u2, q2, τ2, ks2, hl2, hq2, rfl⟩ := hprev h2
  have := h' hq1 hq2
  rw [this] at hl1
  exact StepAt.same_of_linear hl h1 h2 hl1 hl2

/-- Two steps of a rule that happens once log the same actions. -/
theorem Once.acts {r : Rule F A} (ho : Once rules es r) {p p' : List (Entry F A)} {σ σ' : r.Vars}
    {hs hs' : List Nat} (h : StepAt rules es p r σ hs) (h' : StepAt rules es p' r σ' hs') :
    p.length = p'.length ∧ r.actions σ (freshVec p.length r.nFresh) = r.actions σ' (freshVec p'.length r.nFresh) := by
  have hp := ho h h'
  refine ⟨hp, ?_⟩
  have e := h.inst_eq h' hp
  simp only [Rule.instAt, mkInstance, RuleInstance.mk.injEq] at e
  exact List.map_inj_right (fun _ _ h => by cases h; rfl) |>.1 e.2.1

/-- `sapic_once hl hes o origin_F`: the rule of a step `h` happens once, because its premise 0 is the
    linear fact `F(…)` that only the step of a rule that happens once (`o`) stores (`origin_F`, from
    `#tamarin_origin_kit`). -/
syntax "sapic_once " term:max ppSpace term:max ppSpace term:max ppSpace ident : term

macro_rules
  | `(sapic_once $hl $hes $o $orig) => `(Tamarin.SapicR.Once.next $hl $o (fun h => by
      obtain ⟨u, -, hu, hlin⟩ := Tamarin.SapicR.prem0_linear h rfl
      obtain ⟨p', σ', hs', h', hpos⟩ := $orig $hes hu
      first
        | exact ⟨u, p', σ', hs', hlin, h', hpos⟩
        | exact ⟨u, p', σ', hs', hlin, h', hpos.1⟩))

end Tamarin.SapicR

open Lean in
/-- The syntax `stx` with the source position of `ref` (as in `ProofSetup.lean`). -/
private partial def sapicAtRef (ref : Syntax) : Syntax → Syntax
  | .node _ k args => .node (SourceInfo.fromRef ref) k (args.map (sapicAtRef ref))
  | .atom _ v => .atom (SourceInfo.fromRef ref) v
  | .ident _ raw v pre => .ident (SourceInfo.fromRef ref) raw v pre
  | .missing => .missing

open Lean Elab Command in
/-- `#tamarin_origin_kit` for SAPIC theories: Tamarin's translation names variables `x.1`, and the
    kit's uniqueness lemmas `R.unique_x` would be named `R.«unique_«x.1»»`, which Lean does not
    parse. This command elaborates the same text (`originKit`), with these names spelled
    `R.«unique_x.1»`. -/
elab "#sapic_origin_kit" : command => do
  let ref ← getRef
  let env ← getEnv
  let cs := (← getCurrNamespace).components
  let some ci := (List.range cs.length).reverse.findSome? fun k =>
      env.find? ((cs.take (k + 1)).foldl (· ++ ·) .anonymous ++ `originKit)
    | throwError "`originKit` not found: call `#sapic_origin_kit` in the namespace of a theory"
  let some (.lit (.strVal text)) := ci.value?
    | throwError "`originKit` is not a string literal"
  for c in text.splitOn "\n\n/- ruleKit -/\n\n" do
    if c.all Char.isWhitespace then continue
    -- `«unique_«x.1»»` becomes `«unique_x.1»`
    let parts := c.splitOn "«unique_«"
    let c := match parts with
      | [] => c
      | p0 :: rest => rest.foldl (fun acc q =>
          match q.splitOn "»»" with
          | q0 :: qs => acc ++ "«unique_" ++ q0 ++ "»" ++ "»»".intercalate qs
          | [] => acc ++ "«unique_«" ++ q) p0
    match Parser.runParserCategory (← getEnv) `command ("open DY Tamarin in\n" ++ c) "<originKit>" with
    | .error e => throwError m!"originKit: {e}\n{c}"
    | .ok stx => withRef ref <| elabCommand (sapicAtRef ref stx)

