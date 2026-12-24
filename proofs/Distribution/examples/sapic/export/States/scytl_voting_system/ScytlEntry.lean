import Distribution.examples.sapic.export.States.scytl_voting_system.ScytlSession

namespace Scytl_Voting_System.Safety
open Tamarin.Semantics CausalPredecessor
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

variable {ex : Exe} (valid : Valid ex)
include valid

abbrev cid (σ : GS) := Q (val σ "ClientId.1")
abbrev pair (x y : M) : M := .app "pair" [x,y]
abbrev ballot (σ : GS) := pair (val σ "C.1") (pair (val σ "W.1")
  (pair (val σ "EC.1") (pair (val σ "PkId.1") (val σ "P.1"))))
abbrev arg (i : Nat) (f : GFact FV PV E) := f.args.getD i (Q (.pub "0".toUTF8))

-- A board entry carries the same identifier and ballot as the preceding insert.
structure Entry (ex : Exe) (id b : C) where
  start : Nat
  lookup : Nat
  update : Nat
  a : GS
  m : GS
  z : GS
  opened : IsFire ex start R[61] a
  empty : IsFire ex lookup R[63] m
  stored : IsFire ex update R[66] z
  before : start < lookup
  afterLookup : lookup < update
  first : lock a = lock m
  second : lock m = lock z
  client : cid m = id
  index : cid z = id
  value : Q (ballot z) = b

theorem entry {id b : C} {t}
    (seen : ex.trace.actionOccursAt ⟨"InsertBB",false,[id,b]⟩ t) : Nonempty (Entry ex id b) := by
  obtain ⟨ep,he,σ,i,fire,_,event⟩ := Execution.fired_of_action (T := deep) valid seen
  change ep ∈ [(R[67],R[67].actions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ep,he,z,j,_,stored,eq⟩ := fire.origin valid R[67].premises[0] (.head _)
  change ep ∈ [(R[66],R[66].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ep,he,m,k,kj,empty,eq'⟩ := stored.origin valid R[66].premises[0] (.head _)
  change ep ∈ [(R[63],R[63].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ep,he,a,n,nk,opened,eq''⟩ := empty.origin valid R[63].premises[0] (.head _)
  change ep ∈ [(R[61],R[61].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have index : cid z = id := (congrArg (arg 2) eq).trans (show cid σ = id from congrArg (arg 0) event)
  refine ⟨⟨n,k,j,a,m,z,opened,empty,stored,nk,kj,congrArg (arg 0) eq'',congrArg (arg 0) eq',
    (congrArg (arg 2) eq').trans index,index,?_⟩⟩
  apply Eq.trans _ (show Q (ballot σ) = b from congrArg (arg 1) event)
  have hc : Q (val z "C.1") = Q (val σ "C.1") := congrArg (arg 1) eq
  have hw : Q (val z "W.1") = Q (val σ "W.1") := congrArg (arg 6) eq
  have hec : Q (val z "EC.1") = Q (val σ "EC.1") := congrArg (arg 3) eq
  have hk : Q (val z "PkId.1") = Q (val σ "PkId.1") := congrArg (arg 5) eq
  have hp : Q (val z "P.1") = Q (val σ "P.1") := congrArg (arg 4) eq
  simp only [ballot,pair,Q, Msg.cls_app,List.map_cons,List.map_nil] at hc hw hec hk hp ⊢
  rw [hc,hw,hec,hk,hp]

theorem sameInsert {i j σ τ} (f : IsFire ex i R[66] σ) (g : IsFire ex j R[66] τ)
    (same : lock σ = lock τ) : i = j :=
  LinearStages.unique (T := deep) (oneInsert valid (lock τ)) f g
    (p := R[66].premises[0]) (q := R[66].premises[0]) (.head _) (.head _) rfl rfl rfl rfl
    (congrArg some same) rfl

omit valid in
theorem sameStep {i j r s σ τ} (f : IsFire ex i r σ) (g : IsFire ex j s τ)
    (same : i = j) : r.inst E σ = s.inst E τ := by
  subst j
  exact f.same.symm.trans g.same

theorem equal {id b c : C} (x : Entry ex id b) (y : Entry ex id c)
    (same : x.start = y.start) : b = c := by
  have matchLock : lock x.a = lock y.a := by
    exact congrArg (fun r : GroundRuleInstance FV PV E =>
      (r.actions.head?.map Fact.args).getD [] |>.getD 1 (Q (.pub "0".toUTF8))) (sameStep x.opened y.opened same)
  have u := sameInsert valid x.stored y.stored
    (by rw [← x.second, ← y.second, ← x.first, ← y.first, matchLock])
  rw [← x.value, ← y.value]
  exact congrArg (fun r : GroundRuleInstance FV PV E =>
    (r.actions.head?.map Fact.args).getD [] |>.getD 1 (Q (.pub "0".toUTF8))) (sameStep x.stored y.stored u)

end Scytl_Voting_System.Safety
