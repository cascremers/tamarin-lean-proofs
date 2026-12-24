import External.tls13_draft21.Shared.ModelChecks.Ordinary

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace TLS13Draft21.Itinerary
open Tamarin.Semantics Marks Credentials Ordinary

abbrev Plan := List Frame

noncomputable def steps : Store → Plan → Seq
  | _, [] => []
  | s, f :: fs => (f.run,Multiset.ofList (nextStore s f)) :: steps (nextStore s f) fs

def trace (fs : Plan) : Transcript.Tr := fs.map (fun f a => a ∈ f.run.actions)

def ready : Store → Plan → Prop
  | _, [] => True
  | s, f :: fs => Enabled s f ∧ ready (nextStore s f) fs

def generated (i : Nat) (f : Frame) :=
  (f.run.conclusions.head?.map Fact.name ≠ some "Fr") ∨
    f.run = freshInst (cls (.fresh i))

def numbered : Nat → Plan → Prop
  | _, [] => True
  | i, f :: fs => generated i f ∧ numbered (i+1) fs

def included (T : Theory) : Plan → Prop
  | [] => True
  | f :: fs => f.rule ∈ allRules T ∧ included T fs

private theorem follows {T : Theory} {s fs} (mem : included T fs) (en : ready s fs) :
    followsSteps sig (theory T).protocolAndDeductionRules (Multiset.ofList s) (steps s fs) := by
  induction fs generalizing s with
  | nil => exact trivial
  | cons f fs ih =>
    rw [included] at mem
    rw [ready] at en
    exact ⟨step mem.1 en.1,ih mem.2 en.2⟩

private theorem index {k fs i s q} (num : numbered k fs)
    (h : ((steps s fs)[i]?.map Prod.fst) = some (freshInst q)) :
    cls (.fresh (k+i)) = q := by
  induction fs generalizing k i s with
  | nil => simp [steps] at h
  | cons f fs ih =>
    rw [numbered] at num
    cases i with
    | zero =>
      have eq : f.run = freshInst q := Option.some.inj h
      rcases num.1 with ne | e
      · exact False.elim (ne (by rw [eq]; rfl))
      · exact Option.some.inj (congrArg (fun x : Instance =>
          x.conclusions.head?.bind (fun a => a.args.head?)) (e.symm.trans eq))
    | succ i =>
      rw [show k+i.succ = k+1+i by omega]
      exact ih (s := nextStore s f) num.2 h

private theorem view (s : Store) (fs : Plan) : traceOf (steps s fs) = trace fs := by
  induction fs generalizing s with
  | nil => rfl
  | cons f fs ih =>
    rw [steps,traceOf,List.map_cons,← traceOf,ih]
    rfl

theorem legal {T : Theory} {fs : Plan} (mem : included T fs)
    (en : ready [] fs) (num : numbered 0 fs) :
    IsTrace sig (theory T).protocolAndDeductionRules (trace fs) := by
  refine ⟨⟨Multiset.ofList [],steps [] fs⟩,⟨?_,follows mem en,?_⟩,view _ _⟩
  · exact funext fun _ => rfl
  intro i j n l r
  have eq := (index (s := []) (i := i) num l).trans (index (s := []) (i := j) num r).symm
  have e := Term.fresh.inj (TamarinDyLean.freeMessage_injective ok rfl rfl rfl eq)
  simpa using e

#tamarin_check_axioms legal
end TLS13Draft21.Itinerary
