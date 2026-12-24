import Distribution.examples.idbased.Shared.IdBasedIBS4Invariant
import Distribution.examples.idbased.Shared.IdBasedIBS4Exponent

namespace BP_IBS_4.Signature.Exponent
open Tamarin.Semantics
noncomputable section

def Good (v : View) := ∀ p, (v p).scalar = 0 ∧ ∀ n < 0, (v p).point n = false
abbrev Clean (tag : Nat) (m : C) := Good (view tag m)

theorem goodZero : Good zero := fun _ => ⟨rfl,fun _ _ => rfl⟩
theorem goodPub (tag : Nat) (s : PV) : Clean tag (cls (.pub s)) := by
  intro p
  refine ⟨rfl,fun n h => ?_⟩
  exact beq_eq_false_iff_ne.mpr (by omega)
theorem goodFresh (tag x : Nat) (hx : x ≠ tag) : Clean tag (cls (.fresh x)) := by
  intro p
  exact ⟨if_neg hx,fun _ _ => rfl⟩
theorem goodProduct {a b : View} (ha : Good a) (hb : Good b) : Good (product a b) := by
  intro p
  obtain ⟨sa,pa⟩ := ha p
  obtain ⟨sb,pb⟩ := hb p
  exact ⟨by simp [product,sa,sb],fun n hn => by simp [product,pa n hn,pb n hn]⟩
theorem goodInverse {a : View} (ha : Good a) : Good (inverse a) := by
  intro p
  exact ⟨by simp [inverse,(ha p).1],(ha p).2⟩
theorem goodShift {s : Int} {v : View} (hs : 0 ≤ s) (hv : Good v) : Good (shift s v) := by
  intro p
  exact ⟨(hv p).1,fun n hn => (hv p).2 (n-s) (by omega)⟩
theorem goodPairing {v w : View} (hv : Good v) (hw : Good w) : Good (pairing v w) := by
  classical
  intro p
  refine ⟨rfl,fun n hn => decide_eq_false ?_⟩
  rintro ⟨i,j,hi,hj,eq⟩
  by_cases neg : i < 0
  · rw [(hv p).2 i neg] at hi; contradiction
  · rw [(hw p).2 j (by omega)] at hj; contradiction
theorem goodPair {tag : Nat} {a b : M} (ha : Clean tag (cls a)) (hb : Clean tag (cls b)) :
    Clean tag (cls (pair a b)) := by
  rintro (_|⟨(_|_),p⟩)
  · exact goodZero []
  · exact ha p
  · exact hb p

theorem freshIndex {ex : Exe} (valid : Valid ex) {i j r r' σ τ x}
    (f : Fire ex i r σ) (g : Fire ex j r' τ)
    (left : ⟨"Fr",false,[x]⟩ ∈ (r.inst E σ).premises) (right : ⟨"Fr",false,[x]⟩ ∈ (r'.inst E τ).premises) :
    i = j :=
  ex.fresh_consumers_unique valid
    (fun r hr p hp => bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp
      (show R.all (fun r => r.conclusions.all (·.name != "Fr")) = true by decide +kernel) r hr) p hp))
    x f.within g.within (f.same ▸ left) (g.same ▸ right)

structure Ephemeral (ex : Exe) (tag : Nat) where
  index : Nat
  rule : Rule
  subst : GS
  fired : Fire ex index rule subst
  used : ⟨"Fr",false,[cls (.fresh tag)]⟩ ∈ (rule.inst E subst).premises
  phase : rule.actions.length = 2 ∨ rule.actions.length = 7

theorem foreignFresh {ex : Exe} {tag : Nat} (valid : Valid ex) (own : Ephemeral ex tag)
    {i r σ} (f : Fire ex i r σ) (s : String) (used : ⟨"Fr",false,[cls (F σ s)]⟩ ∈ (r.inst E σ).premises)
    (phase : r.actions.length ≠ 2 ∧ r.actions.length ≠ 7) : Clean tag (cls (F σ s)) := by
  obtain ⟨x,hx⟩ := f.sorted ⟨s,.fresh⟩
  change F σ s = .fresh x at hx
  rw [hx] at used ⊢
  apply goodFresh
  rintro rfl
  have eq := freshIndex valid f own.fired used own.used
  subst i
  have here := f.same
  have size := congrArg (fun gr : GroundRuleInstance FV PV E => gr.actions.length) (here.symm.trans own.fired.same)
  simp only [Rule.inst,List.length_map] at size
  rcases own.phase with h|h
  · exact phase.1 (size.trans h)
  · exact phase.2 (size.trans h)

theorem freshPositive (tag : Nat) {ex : Exe} {i r σ} (f : Fire ex i r σ) (s : String) :
    0 ≤ (view tag (cls (F σ s)) []).scalar := by
  obtain ⟨x,hx⟩ := f.sorted ⟨s,.fresh⟩
  change F σ s = .fresh x at hx
  rw [hx]
  change 0 ≤ if x = tag then (1 : Int) else 0
  split <;> decide

def safeFact (tag : Nat) (f : GFact FV PV E) : Prop :=
  match f.name,f.args with
  | "K",[x] | "In",[x] | "Out",[x] | "IB_MasterPrivateKey",[_,x] => Clean tag x
  | "IB_Identity",[_,id,_,a,_,s] => Clean tag id ∧ Clean tag a ∧ Clean tag s
  | _,_ => True

theorem flowStep {ex : Exe} {tag : Nat} (valid : Valid ex) (own : Ephemeral ex tag)
    {i r σ} (fire : Fire ex i r σ) (mem : r ∈ R ++ [freshRule])
    (pre : ∀ p ∈ r.premises, safeFact tag (p.inst E σ))
    (p) (hm : p ∈ r.conclusions ++ r.actions) : safeFact tag (p.inst E σ) := by
  change r ∈ [R[0], R[1], R[2], R[3], R[4], R[5], R[6], R[7], R[8], R[9], R[10], R[11], R[12], R[13], R[14], R[15], R[16], R[17], R[18], R[19], R[20], R[21], R[22], R[23], R[24], R[25], R[26], R[27], R[28], R[29], R[30],freshRule] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h0 := pre R[0].premises[0] (.head _)
    repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    exact h0.2.2
  · have h0 := pre R[1].premises[0] (.head _)
    repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    exact h0.2.1
  · have h0 := pre R[2].premises[0] (.head _)
    repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    all_goals exact h0
  · repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    · exact foreignFresh valid own fire "IBMasterPrivateKey" (.head _) (by decide)
    · exact goodPair (goodPub tag _) (goodShift (freshPositive tag fire "IBMasterPrivateKey") (goodPub tag "P".toUTF8))
  · repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    · exact foreignFresh valid own fire "IBMasterPrivateKey" (.head _) (by decide)
    · exact goodPair (goodPub tag _) goodZero
  · repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    obtain ⟨_,hp⟩ := fire.sorted ⟨"A",.pub⟩
    refine ⟨?_,goodZero,goodZero⟩
    change Clean tag (cls (P σ "A"))
    unfold P; rw [hp]; apply goodPub
  · have h1 := pre R[6].premises[1] (.tail _ (.head _))
    repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    exact goodPair (goodShift (freshPositive tag fire "a") (goodPub tag "P".toUTF8)) h1.1
  · have h0 := pre R[7].premises[0] (.head _)
    repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    exact goodPair h0.1 (goodPair (goodShift (freshPositive tag fire "b") (goodPub tag "P".toUTF8)) goodZero)
  · repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    exact goodZero
  · repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
  · have h0 := pre R[10].premises[0] (.head _)
    repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    all_goals exact h0
  · have h0 := pre R[11].premises[0] (.head _)
    repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    all_goals exact h0
  · repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    exact foreignFresh valid own fire "x" (.head _) (by decide)
  · repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    obtain ⟨_,hp⟩ := fire.sorted ⟨"x",.pub⟩
    change Clean tag (cls (P σ "x"))
    unfold P; rw [hp]; apply goodPub
  · have h0 := pre R[14].premises[0] (.head _)
    have h1 := pre R[14].premises[1] (.tail _ (.head _))
    repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    exact goodPair h0 h1
  · have h0 := pre R[15].premises[0] (.head _)
    repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    exact fun p => h0 (false :: p)
  · have h0 := pre R[16].premises[0] (.head _)
    repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    exact fun p => h0 (true :: p)
  · have h0 := pre R[17].premises[0] (.head _)
    have h1 := pre R[17].premises[1] (.tail _ (.head _))
    repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    exact goodShift (Int.le_of_eq (h1 []).1.symm) h0
  · have h0 := pre R[18].premises[0] (.head _)
    have h1 := pre R[18].premises[1] (.tail _ (.head _))
    repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    exact goodProduct h0 h1
  · have h0 := pre R[19].premises[0] (.head _)
    repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    exact goodInverse h0
  · repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    exact goodZero
  · repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    exact goodZero
  · have h0 := pre R[22].premises[0] (.head _)
    have h1 := pre R[22].premises[1] (.tail _ (.head _))
    repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    exact goodShift (Int.le_of_eq (h0 []).1.symm) h1
  · have h0 := pre R[23].premises[0] (.head _)
    have h1 := pre R[23].premises[1] (.tail _ (.head _))
    repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    exact goodPairing h0 h1
  all_goals repeat' first
    | exact (List.not_mem_nil hm).elim
    | obtain rfl | hm := List.mem_cons.mp hm
    | exact True.intro
  all_goals first
    | exact goodZero
    | have h := pre _ (List.Mem.head _); exact h

end
end BP_IBS_4.Signature.Exponent
