import Distribution.examples.loops.TESLA_Scheme2_lossless.ReplayModel
import Distribution.examples.loops.TESLA_Scheme2_lossless.TeslaLosslessShared

run_cmd TeslaLosslessShared.model
run_cmd TeslaLosslessShared.allocation

namespace TESLA_Scheme2_lossless.Auth
open Tamarin.Semantics
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

structure Epoch (ex : Exe) where
  index : Nat
  subst : GS
  fire : Fired ex index R[4] subst
  allocated : Seed ex (root (X subst "kZero"))

noncomputable abbrev Epoch.top {ex} (e : Epoch ex) := X e.subst "kZero"
noncomputable abbrev Epoch.owner {ex} (e : Epoch ex) := P e.subst "S"
theorem Epoch.expired {ex} (valid : Valid ex) (e : Epoch ex) :
    event ex "Expired" [e.top] (tick e.index) := by
  change ex.trace.actionOccursAt ⟨"Expired",false,[Q (message (X e.subst "kZero"))]⟩ _
  rw [messageClass]
  exact (e.fire.firingAt valid).action R[4].actions[0] (.head _)

noncomputable def generator (seed : V) (f : GFact FV PV E) : Bool := by
  classical
  exact match f.name,f.args with
    | "Gen",[k] => decide (root (view k) = seed)
    | _,_ => false

noncomputable def initialSender (seed : V) (f : GFact FV PV E) : Bool := by
  classical
  exact match f.name,f.args with
    | "Sender1",[_,k] => decide (root (view k) = seed)
    | _,_ => false

private theorem seedBalance (seed : V) {g : GroundRuleInstance FV PV E} (inst : IsGroundInstance deep.sig (R ++ [freshRule]) g) :
    g.conclusions.countP (initialSender seed) + g.conclusions.countP (generator seed) ≤
    (g.premises.filter (fun f => !f.persistent)).countP (generator seed) + lfacts g.premises ⟨"Fr",false,[Q (message seed)]⟩ := by
  classical
  obtain ⟨r,hr,σ,sorted,rfl⟩ := inst
  change r ∈ [R[0],R[1],R[2],R[3],R[4],R[5],R[6],R[7],R[8],R[9],R[10],R[11],R[12],R[13],R[14],R[15],R[16],R[17],R[18],R[19],R[20],R[21],R[22],R[23],R[24],freshRule] at hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact Nat.zero_le _ | exact Nat.le_add_right _ _ | skip
  · obtain ⟨n,h⟩ := sorted ⟨"seed",.fresh⟩
    have atom : F σ "seed" = .nonce n := by unfold F fresh; rw [h]; rfl
    change 0 + [R[2].conclusions[0].inst E σ].countP (generator seed) ≤ 0 + _
    simp only [List.countP_cons,List.countP_nil,Nat.zero_add]
    by_cases same : root (F σ "seed") = seed
    · have bit : generator seed (R[2].conclusions[0].inst E σ) = true := decide_eq_true same
      rw [bit]
      rw [atom] at same
      change V.nonce n = seed at same
      have q := (messageClass (fresh σ "seed")).symm.trans (congrArg (fun x => Q (message x)) (atom.trans same))
      apply Multiset.toSet_ofList.mpr
      exact List.mem_filter.mpr ⟨by rw [← q]; exact .head _,rfl⟩
    · have bit : generator seed (R[2].conclusions[0].inst E σ) = false := decide_eq_false same
      rw [bit]
      exact Nat.zero_le _
  · change 0 + [R[3].conclusions[0].inst E σ,R[3].conclusions[1].inst E σ].countP (generator seed) ≤
      [R[3].premises[0].inst E σ].countP (generator seed) + _
    have same : generator seed (R[3].conclusions[0].inst E σ) = generator seed (R[3].premises[0].inst E σ) := rfl
    have no : generator seed (R[3].conclusions[1].inst E σ) = false := rfl
    simp only [List.countP_cons,List.countP_nil,same,no,Nat.zero_add,Bool.false_eq_true,ite_false]
    omega

/-- Only one sender can start with a given seed. Each generation step passes on
one linear fact whose current key has the same root. -/
theorem Epoch.agree {ex} (valid : Valid ex) (e e' : Epoch ex) (rooted : root e.top = root e'.top) :
    e.top = e'.top ∧ e.owner = e'.owner := by
  classical
  let seed := root e.top
  let started := fun (step : GroundRuleInstance FV PV E × State FV PV E) => step.1.conclusions.countP (initialSender seed)
  have total := LinearBudget.sum_balance ex.seq started (fun s => s.1.conclusions.countP (generator seed))
    (fun s => (s.1.premises.filter (fun f => !f.persistent)).countP (generator seed))
    (fun s => lfacts s.1.premises ⟨"Fr",false,[Q (message seed)]⟩) (by
      intro s hs
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hs
      exact seedBalance seed (followsSteps_instance valid.2.1 hi))
  have spent := ex.marked_consumption valid (generator seed)
  have fresh := ex.fresh_consumption_bound valid (fun rr hr p hp => bne_iff_ne.mp
    (List.all_eq_true.mp (List.all_eq_true.mp clean rr hr) p hp)) (Q (message seed))
  have one : (ex.seq.map started).sum ≤ 1 := by omega
  have positive (x : Epoch ex) (h : root x.top = seed) : 0 < started (ex.seq[x.index]'x.fire.within) := by
    change 0 < (ex.seq[x.index]'x.fire.within).1.conclusions.countP _
    rw [x.fire.same]
    refine List.countP_pos_iff.mpr ⟨R[4].conclusions[0].inst E x.subst,.head _,?_⟩
    change @decide (root (X x.subst "kZero") = seed) (Classical.propDecidable _) = true
    exact decide_eq_true h
  have atStep := Execution.unique_index_of_sum_le_one started one e.fire.within e'.fire.within (positive e rfl) (positive e' rooted.symm)
  have same := sameStep e.fire e'.fire atStep
  have extract (n : Nat) := congrArg (fun s : GroundRuleInstance FV PV E =>
    (s.conclusions.head?.map Fact.args).getD [] |>.getD n (Q (.pub "0".toUTF8))) same
  exact ⟨congrArg view (extract 1),congrArg view (extract 0)⟩

end TESLA_Scheme2_lossless.Auth
