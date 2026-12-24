import External.tls13_draft21.Shared.ModelChecks.Itinerary

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace TLS13Draft21.Observations
open Tamarin.Semantics Marks Credentials Ordinary Itinerary

def table (fs : Plan) (name : String) : List (Rat × List Q) :=
  fs.zipIdx.flatMap fun p =>
    (p.1.run.actions.filter fun a => a.name == name && !a.persistent).map fun a => (tick p.2,a.args)

theorem atRow {fs name xs t} : (Itinerary.trace fs).actionOccursAt (row name xs) t ↔
    (t,xs) ∈ table fs name := by
  constructor
  · rintro ⟨k,rfl,⟨lo,hi⟩,atK⟩
    cases k with
    | zero => omega
    | succ i =>
      simp only [Itinerary.trace,List.length_map] at hi
      have h := List.getElem?_eq_getElem (show i < fs.length from hi)
      simp only [Trace.at,Itinerary.trace,Nat.add_sub_cancel,List.getElem?_map,h,
        Option.map_some,Option.getD_some] at atK
      refine List.mem_flatMap.mpr ⟨(fs[i],i),List.mem_zipIdx_iff_getElem?.mpr h,?_⟩
      exact List.mem_map.mpr ⟨row name xs,List.mem_filter.mpr ⟨atK,by simp⟩,rfl⟩
  · intro h
    obtain ⟨⟨f,i⟩,idx,mem⟩ := List.mem_flatMap.mp h
    have occ : fs[i]? = some f := List.mem_zipIdx_iff_getElem?.mp idx
    obtain ⟨⟨s,b,args⟩,m,eq⟩ := List.mem_map.mp mem
    obtain ⟨ha,r⟩ := List.mem_filter.mp m
    simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at r
    change (tick i,args) = (t,xs) at eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨rfl,rfl⟩ := r
    have lt := (List.getElem?_eq_some_iff.mp occ).choose
    refine ⟨i+1,rfl,⟨by omega,by simp only [Itinerary.trace,List.length_map]; omega⟩,?_⟩
    simp only [Trace.at,Itinerary.trace,Nat.add_sub_cancel,List.getElem?_map,occ,
      Option.map_some,Option.getD_some]
    exact ha

structure Checks (fs : Plan) : Prop where
  equal : ∀ t x y, (t,[x,y]) ∈ table fs "Eq" → x = y
  distinct : ∀ t x y, (t,[x,y]) ∈ table fs "Neq" → x ≠ y
  generated : ∀ i j a x y, (i,[a,x]) ∈ table fs "GenLtk" → (j,[a,y]) ∈ table fs "GenLtk" → i = j
  sameRole : ∀ i j a u v c d, (i,[u,a,c]) ∈ table fs "Start" → (j,[v,a,d]) ∈ table fs "Start" → c = d

theorem admits {fs} (h : Checks fs) : B.Admits (Itinerary.trace fs) := by
  intro ρ mem
  change ρ ∈ [B.restrictions[0],B.restrictions[1],B.restrictions[2],B.restrictions[3]] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · intro θ _ x _ y _ t seen
    exact Msg.cls_eq_iff.mp (h.equal t (cls x) (cls y) (atRow.mp seen))
  · intro θ _ x _ y _ t seen eq
    exact h.distinct t (cls x) (cls y) (atRow.mp seen) (Msg.cls_eq_iff.mpr eq)
  · intro θ _ a _ x _ y _ i j seen
    exact h.generated i j (cls a) (cls x) (cls y) (atRow.mp seen.1) (atRow.mp seen.2)
  · intro θ _ a _ u _ v _ c _ d _ i j seen
    exact Msg.cls_eq_iff.mp (h.sameRole i j (cls a) (cls u) (cls v) (cls c) (cls d)
      (atRow.mp seen.1) (atRow.mp seen.2))

def initial : Valuation FV PV := ⟨assign ⟨[],[],[]⟩,fun _ => 0⟩
theorem initial_ok : initial.RespectsSorts sig := sorted _

#tamarin_check_axioms atRow
#tamarin_check_axioms admits
end TLS13Draft21.Observations
