import Distribution.examples.idbased.Shared.IBSSimplifiedAlivenessModel
import TamarinDyLean.ProtocolProofs.AllocationAction
import TamarinDyLean.ProtocolProofs.AllocationConclusion

namespace SimplifiedIBS
open Tamarin.Semantics
open BP_IBS_4.Signature.Exponent (View shift)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
noncomputable section

abbrev R (p : Bool) (i : Nat) := (T p).rules.getD i freshRule
abbrev row {p} (name : String) (xs : List (C p)) : GFact FV PV (E p) := ⟨name,false,xs⟩
abbrev Fire {p} (ex : Execution FV PV (E p)) := Execution.Fired (T p) ex
abbrev Valid {p} (ex : Execution FV PV (E p)) := ex.Valid (T p).sig (T p).protocolAndDeductionRules

structure History (p : Bool) where
  ex : Execution FV PV (E p)
  valid : Valid ex
  who : C p
  noUser : ∀ t, ¬ ex.trace.actionOccursAt (row "Reveal" [cls p (lit "ID_SIGN"),who]) t
  noMaster : ∀ t, ¬ ex.trace.actionOccursAt (row "Reveal" [cls p (lit "PKG"),cls p (lit "SIGN")]) t
  noResponse : ∀ {i σ}, Fire ex i (R p 6) σ → cls p (V σ "Resp") ≠ who

def History.selected {p} (h : History p) (n : FV) : Bool := by
  classical
  exact decide (Execution.AllocatedWithAction h.ex (cls p (.fresh n)) (row "Once" [cls p (lit "SIGN")]))

abbrev History.obs {p} (h : History p) := observed h.who h.selected
abbrev History.clean {p} (h : History p) (x : M) := Safe (h.obs (cls p x))

def History.state {p} (h : History p) (f : GFact FV PV (E p)) : Prop :=
  let q (j : Nat) := f.args[j]?.getD (cls p (lit ""))
  let v (j : Nat) := h.obs (q j)
  match f.name with
  | "In" | "Out" | "K" => Safe (v 0)
  | "IB_MasterPrivateKey" => (q 0 = cls p (lit "SIGN") → (v 1 []).scalar = 1) ∧
      (q 0 ≠ cls p (lit "SIGN") → Safe (v 1))
  | "IB_Identity" => Safe (v 1) ∧ (v 3 []).point 9 = true ∧ (q 1 ≠ h.who → Safe (v 4))
  | "St_Ini_1" => (v 3 []).point 9 = true
  | _ => True

abbrev All {α : Type} (f : α → Prop) (xs : List α) := xs.foldr (fun x next => f x ∧ next) True

theorem all_iff {α : Type} {f : α → Prop} (xs : List α) : All f xs ↔ ∀ x ∈ xs, f x := by
  induction xs with
  | nil => simp [All]
  | cons x xs ih => simp only [All,List.foldr_cons,List.mem_cons,forall_eq_or_imp]; exact and_congr_right (fun _ => ih)

def Preserves {p} (h : History p) (r : Rule) : Prop :=
  ∀ i σ, Fire h.ex i r σ → All h.state (r.inst (E p) σ).premises →
    All h.state ((r.inst (E p) σ).conclusions ++ (r.inst (E p) σ).actions)

private theorem History.tag {p i r σ} (h : History p) (fire : Fire h.ex i r σ) (s : String)
    (fr : row "Fr" [cls p (F σ s)] ∈ (r.inst (E p) σ).premises) :
    ∃ n, F σ s = .fresh n ∧ (h.selected n = true ↔ row "Once" [cls p (lit "SIGN")] ∈ (r.inst (E p) σ).actions) := by
  obtain ⟨n,value⟩ := fire.sorted ⟨s,.fresh⟩
  change F σ s = .fresh n at value
  refine ⟨n,value,?_⟩
  rw [value] at fr
  simp only [History.selected,decide_eq_true_eq]
  exact fire.allocation_action h.valid (by cases p <;> decide +kernel) _ fr _

private theorem freshClean {p} (h : History p) {n : FV} (empty : h.selected n = false) :
    h.clean (.fresh n) := by
  intro path
  exact ⟨by change (if h.selected n then 1 else 0) = (0 : Int); rw [empty]; rfl,fun _ _ => rfl⟩

private theorem nonnegative {p i r σ} (h : History p) (fire : Fire h.ex i r σ) (name : String) :
    0 ≤ degree h.who h.selected (F σ name) := by
  obtain ⟨n,value⟩ := fire.sorted ⟨name,.fresh⟩
  change F σ name = .fresh n at value
  rw [value]
  change 0 ≤ (if h.selected n then (1 : Int) else 0)
  split <;> decide

private theorem privateUser {p} (h : History p) : Preserves h (R p 0) := by
  intro i σ fire pre
  have unseen : cls p (V σ "A") ≠ h.who := by
    intro same
    have act := (fire.firingAt h.valid).action ((R p 0).actions.getD 0 ⟨"",false,[]⟩) (by cases p <;> exact .head _)
    apply h.noUser _
    rw [← same]
    cases p <;> exact act
  cases p <;> exact ⟨pre.1.2.2 unseen,trivial,trivial⟩

private theorem privateMaster {p} (h : History p) : Preserves h (R p 1) := by
  intro i σ fire pre
  have unseen : cls p (V σ "PKG") ≠ cls p (lit "SIGN") := by
    intro same
    have act := (fire.firingAt h.valid).action ((R p 1).actions.getD 0 ⟨"",false,[]⟩) (by cases p <;> exact .head _)
    apply h.noMaster _
    rw [← same]
    cases p <;> exact act
  cases p <;> exact ⟨pre.1.2 unseen,trivial,trivial⟩

private theorem authGen {p} (h : History p) : Preserves h (R p 2) := by
  intro i σ fire _
  obtain ⟨n,value,tag⟩ := h.tag fire "IBMasterPrivateKey" (by cases p <;> exact .head _)
  have different := labelsDistinct p
  have notSign : h.selected n = false := by
    apply Bool.eq_false_iff.mpr
    intro selected
    have seen := tag.mp selected
    have concrete : row "Once" [cls p (lit "SIGN")] = row "Once" [cls p (lit "AUTH")] := by
      cases p <;> exact List.mem_singleton.mp seen
    exact different ((List.cons.inj (congrArg Fact.args concrete)).1.symm)
  have key := generatorSafe (who := h.who) (master := h.selected) (F σ "IBMasterPrivateKey") "Pauth" (nonnegative h fire _)
  have wire := pairSafe (publicSafe "AUTH".toUTF8) key
  have safe : h.clean (F σ "IBMasterPrivateKey") := value ▸ freshClean h notSign
  cases p <;> exact ⟨⟨fun eq => (different eq).elim,fun _ => safe⟩,wire,trivial,trivial⟩

private theorem signGen {p} (h : History p) : Preserves h (R p 3) := by
  intro i σ fire _
  obtain ⟨n,value,tag⟩ := h.tag fire "IBMasterPrivateKey" (by cases p <;> exact .head _)
  have marked := tag.mpr (by cases p <;> exact .head _)
  have weight : degree h.who h.selected (F σ "IBMasterPrivateKey") = 1 := by
    rw [value]; change (if h.selected n then 1 else 0) = (1 : Int); rw [marked]; rfl
  have key := generatorSafe (who := h.who) (master := h.selected) (F σ "IBMasterPrivateKey") "Psign" (nonnegative h fire _)
  have wire := pairSafe (publicSafe "SIGN".toUTF8) key
  cases p <;> exact ⟨⟨fun _ => weight,fun ne => (ne rfl).elim⟩,wire,trivial,trivial⟩

private theorem identity {p} (h : History p) : Preserves h (R p 4) := by
  intro i σ fire pre
  obtain ⟨id,value⟩ := fire.sorted ⟨"A",.pub⟩
  change P σ "A" = .pub id at value
  have good : h.clean (P σ "A") := value ▸ publicSafe id
  have one : degree h.who h.selected (V σ "Sign_IBMasterPrivateKey") = 1 := by cases p <;> exact pre.2.1.1 rfl
  have pubKey : ((h.obs (cls p (pm (V σ "Sign_IBMasterPrivateKey") (lit "Psign")))) []).point 9 = true := by
    change decide (9 - degree h.who h.selected (V σ "Sign_IBMasterPrivateKey") = 8) = true
    rw [one]; decide
  cases p <;> exact ⟨⟨good,pubKey,fun other => unmappedSafe other _⟩,trivial,trivial,trivial⟩

private theorem start {p} (h : History p) : Preserves h (R p 5) := by
  intro i σ fire pre
  have key := generatorSafe (who := h.who) (master := h.selected) (F σ "a") "Pauth" (nonnegative h fire _)
  cases p <;> exact ⟨pairSafe key pre.2.1.1,pre.2.1.2.1,trivial,trivial,trivial⟩

private theorem response {p} (h : History p) : Preserves h (R p 6) := by
  intro i σ fire pre
  have quiet := h.noResponse fire
  have key := generatorSafe (who := h.who) (master := h.selected) (F σ "b") "Pauth" (nonnegative h fire _)
  cases p <;> exact ⟨pairSafe pre.1.1 (pairSafe key (scaledHashSafe _ _ (pre.1.2.2 quiet))),trivial,
    trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩

theorem protocol {p} (h : History p) (r : Rule) (mem : r ∈ (T p).rules) : Preserves h r := by
  have roles : (T p).rules = [R p 0,R p 1,R p 2,R p 3,R p 4,R p 5,R p 6,R p 7] := by cases p <;> rfl
  rw [roles] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact privateUser h
  · exact privateMaster h
  · exact authGen h
  · exact signGen h
  · exact identity h
  · exact start h
  · exact response h
  · cases p <;> exact fun _ _ _ _ => ⟨trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩

theorem freshKnowledge {p} (h : History p) : Preserves h freshKRule := by
  intro i σ fire _
  obtain ⟨n,value,tag⟩ := h.tag fire "x" (.head _)
  have noMark := Bool.eq_false_iff.mpr (fun x => List.not_mem_nil (tag.mp x))
  exact ⟨show h.clean (F σ "x") from value ▸ freshClean h noMark,trivial⟩

end
end SimplifiedIBS
