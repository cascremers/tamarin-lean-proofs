import Distribution.examples.loops.TESLA_Scheme2.Theory
import TamarinDyLean.DyLeanProof
import TamarinDyLean.Traces.Origin

#tamarin_dylean TESLA_Scheme2.deep as TESLA_Scheme2.DyLean

namespace TESLA_Scheme2.DyLean
#tamarin_model_correspondence
open Tamarin Tamarin.Semantics TamarinDyLean DY

private abbrev history := List (Entry DFact DFact)
private abbrev protocol := deep.rules.map (Rule.model sig)
private abbrev generator := Rule.model sig Gen_Step.deep
private abbrev link (c : Bytes) := appN sig "f" [c]
private abbrev stored (seed c : Bytes) : DFact := ⟨"Gen", false, [seed, c]⟩

private theorem link_inj {a b : Bytes} (eq : link a = link b) : a = b := by
  simpa [link, appN_of_freeSymN sig (f := "f") (by decide), node_eq_node] using eq

private theorem fresh_ne_link (n : Nat) (c : Bytes) : freshValue n 32 ≠ link c := by
  intro eq
  have fresh : isFresh (freshValue n 32) = true := by simp [isFresh, freshValue, BytesView.view?_pack]
  rw [eq, show link c = node "f" [c] from appN_of_freeSymN sig (by decide) _] at fresh
  simp [isFresh, bytes_disjoint.rnd_node] at fresh

syntax "tesla_cases" ident : tactic
set_option hygiene false in
macro_rules
  | `(tactic| tesla_cases $h) => `(tactic| (
  simp only [protocol, deep, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false] at $h:ident
  rcases $h:ident with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl))

syntax "tesla_rule" (Lean.Parser.Tactic.location)? : tactic
set_option hygiene false in
macro_rules
  | `(tactic| tesla_rule $[$loc]?) => `(tactic| simp (config := {decide := true})
    [generator, Rule.model, Generate_Keypair.deep, Gen_Start.deep, Gen_Step.deep, Gen_Stop.deep,
     Sender0.deep, Receiver0a.deep, Receiver0b.deep, Sender.deep, Receiver.deep, CheckAuth0.deep,
     CheckAuth.deep, CheckAuthClaim.deep, Rule.premE, Rule.factE, Prem.fact, Term.ev, Term.evs,
     Rule.env, Rule.frVars, List.idxOf?, List.findIdx?, List.findIdx?.go, stored] $[$loc]?)

/-- A generator step consumes the linear state for its predecessor key. -/
private theorem predecessor {es pre : history} {σ : generator.Vars} {hs : List Nat}
    (step : StepAt protocol es pre generator σ hs) :
    ∃ u, es[u]? = some (.st (.user (stored (σ ⟨"seed", .msg⟩) (σ ⟨"chain", .msg⟩)))) ∧
      (generator.instAt σ hs pre.length).linear[0]? = some u ∧ u < pre.length := by
  have len := step.checks.1
  tesla_rule at len
  match hs, len with
  | [u], _ =>
    have hp := step.prem
    tesla_rule at hp
    exact ⟨u, hp.2, rfl, hp.1⟩

/-- The state for a chain key is its fresh root or the unique output of a generator step. -/
private theorem origin {es : history} (run : ReachableE protocol es) {seed c : Bytes} {t : Nat}
    (present : es[t]? = some (.st (.user (stored seed c)))) :
    (∃ n, c = freshValue n 32 ∧ t = n + 2) ∨
    (∃ (pre : history) (σ : generator.Vars) (hs : List Nat), StepAt protocol es pre generator σ hs ∧
      c = link (σ ⟨"chain", .msg⟩) ∧ t = pre.length + 1) := by
  obtain ⟨pre, r, σ, hs, i, hi, step, eq, pos⟩ := fact_origin run present
  have member := step.mem
  tesla_cases member
  all_goals have occurs := List.getElem_mem hi
  all_goals rw [eq] at occurs
  all_goals try (tesla_rule at occurs; done)
  · have size : i < 1 := hi
    have iz : i = 0 := by omega
    subst i
    tesla_rule at eq pos
    exact .inl ⟨pre.length, eq.2.symm, by omega⟩
  · have size : i < 2 := hi
    match i, size with
    | 0, _ =>
      tesla_rule at eq pos
      exact .inr ⟨pre, σ, hs, step, eq.2.symm, by omega⟩
    | 1, _ => tesla_rule at eq

private theorem unique_state {es : history} (run : ReachableE protocol es) (linear : Tamarin.LinearE es) :
    ∀ t, ∀ {s s' c : Bytes} {t' : Nat}, es[t]? = some (.st (.user (stored s c))) →
      es[t']? = some (.st (.user (stored s' c))) → t = t' := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
    intro s s' c t' first second
    rcases origin run first with ⟨i, hi, rfl⟩ | ⟨p, σ, hs, step, hi, rfl⟩ <;>
      rcases origin run second with ⟨j, hj, rfl⟩ | ⟨q, τ, ht, next, hj, rfl⟩
    · rw [(freshValue_inj₂ (hi.symm.trans hj)).1]
    · exact (fresh_ne_link _ _ (hi.symm.trans hj)).elim
    · exact (fresh_ne_link _ _ (hj.symm.trans hi)).elim
    · have eq := link_inj (hi.symm.trans hj)
      obtain ⟨u, hu, hlu, lt⟩ := predecessor step
      obtain ⟨v, hv, hlv, _⟩ := predecessor next
      have same := ih u (by omega) hu (by rw [eq]; exact hv)
      subst v
      rw [StepAt.same_of_linear linear step next hlu hlv]

private theorem key_event {es : history} (run : ReachableE protocol es) {i : Nat} {key : Bytes}
    (seen : ActionAt (build es) i (.user (⟨"ChainKey", false, [key]⟩ : DFact))) :
    ∃ (pre : history) (σ : generator.Vars) (hs : List Nat), StepAt protocol es pre generator σ hs ∧
      i = pre.length ∧ key = link (σ ⟨"chain", .msg⟩) := by
  obtain ⟨ri, he, ha⟩ := (actionAt_build trace_disjoint es _ _).1 seen
  obtain ⟨pre, r, σ, hs, step, pos, _, mem⟩ := user_action_origin run he ha
  have member := step.mem
  tesla_cases member
  all_goals try (tesla_rule at mem; done)
  tesla_rule at mem pos
  exact ⟨pre, σ, hs, step, pos, mem⟩

theorem chain_keys_unique_proof : chain_keys_unique := by
  apply (semantics_iff chain_keys_unique.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
  simp only [Holds, DSL.Holds, chain_keys_unique.deep, AllTraces, Theory.formula]
  intro tr reachable linear _
  obtain ⟨es, rfl, run⟩ := build_of_reachable trace_disjoint reachable
  have lin := (linear_build trace_disjoint es).1 linear
  simp (config := {decide := true}) [Formula.dsl, updTime, updEnv, Term.ev, theoryData]
  rintro key i j first second
  obtain ⟨p, σ, hs, step, rfl, hi⟩ := key_event run first
  obtain ⟨q, τ, ht, next, rfl, hj⟩ := key_event run second
  obtain ⟨u, hu, hlu, _⟩ := predecessor step
  obtain ⟨v, hv, hlv, _⟩ := predecessor next
  have eq := link_inj (hi.symm.trans hj)
  have same := unique_state run lin u hu (by rw [eq]; exact hv)
  subst v
  exact StepAt.same_of_linear lin step next hlu hlv

end TESLA_Scheme2.DyLean
