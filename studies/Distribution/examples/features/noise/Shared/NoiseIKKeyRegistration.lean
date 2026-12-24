import Distribution.examples.features.noise.Shared.NoiseIKSecurityModel
import TamarinDyLean.ProtocolProofs.QuotientApplication

namespace secrecy_2_IK.Security
open Tamarin.Semantics DHObservation
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

noncomputable abbrev publicShare (x : C) := MsgE.applySym "exp" [cls (pub "g"),x]
theorem shareClass (x : M) : cls (share x) = publicShare (cls x) := Msg.cls_app (E := E) "exp" [pub "g",x]

inductive Issued (ex : Exe) : Bool → C → Prop
  | static {i σ} (fire : Fire ex i R[15] σ) : Issued ex false (cls (F σ "key"))
  | ephemeral {i σ} (fire : Fire ex i R[17] σ) : Issued ex true (cls (F σ "e"))

abbrev honesty (e : Bool) := if e then "HonestEk" else "HonestPk"
abbrev disclosure (e : Bool) := if e then "RevealEk" else "RevealLtk"
abbrev Protected (ex : Exe) (e : Bool) (share : C) := Seen ex (honesty e) share ∧ ¬ Seen ex (disclosure e) share

theorem Issued.honest {ex e x} (valid : Valid ex) (key : Issued ex e x) : Seen ex (honesty e) (publicShare x) := by
  cases key with
  | static fire =>
    rw [← shareClass]
    exact ⟨_,(fire.firingAt valid).action R[15].actions[0] (.head _)⟩
  | ephemeral fire =>
    rw [← shareClass]
    exact ⟨_,(fire.firingAt valid).action R[17].actions[0] (.head _)⟩

theorem fromStatic {ex i r σ} (valid : Valid ex) (f : Fire ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    (x : M) (name : p.name = "Pk") (arg : (p.inst E σ).args[0]? = some (cls x)) : Issued ex false (cls x) := by
  obtain ⟨ep,he,τ,j,_,g,eq⟩ := f.origin valid p mem
  rw [name] at he
  change ep ∈ [(R[15],R[15].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have same : cls (F τ "key") = cls x := Option.some.inj ((col eq 0).trans arg)
  exact same ▸ Issued.static g

theorem fromEphemeral {ex i r σ} (valid : Valid ex) (f : Fire ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    (x : M) (name : p.name = "Ek" ∨ p.name = "RevealableEk") (arg : (p.inst E σ).args[0]? = some (cls x)) :
    Issued ex true (cls x) := by
  obtain ⟨ep,he,τ,j,_,g,eq⟩ := f.origin valid p mem
  rcases name with h | h <;> rw [h] at he
  · change ep ∈ [(R[17],R[17].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    exact (show cls (F τ "e") = cls x from Option.some.inj ((col eq 0).trans arg)) ▸ Issued.ephemeral g
  · change ep ∈ [(R[17],R[17].conclusions[2])] at he
    obtain rfl := List.mem_singleton.mp he
    exact (show cls (F τ "e") = cls x from Option.some.inj ((col eq 0).trans arg)) ▸ Issued.ephemeral g

theorem sameWeight {ex : Exe} (x : M) (n : FV) (picked : selected ex n = true)
    (eq : cls (share (.fresh n)) = cls (share x)) : weight ex x = 1 := by
  have bit := congrArg (fun q : C => ((view ex q) []).2 1) eq
  change decide (1 + (atom (selected ex n) []).1 = (2 : Fin 3)) = decide (1 + weight ex x = (2 : Fin 3)) at bit
  rw [picked] at bit
  have h : 1 + weight ex x = (2 : Fin 3) := of_decide_eq_true bit.symm
  exact (show ∀ z : Fin 3, 1 + z = 2 → z = 1 by decide) _ h

theorem protectedWeight {ex e} (valid : Valid ex) (x : M) (h : Protected ex e (cls (share x))) : weight ex x = 1 := by
  classical
  obtain ⟨⟨t,seen⟩,quiet⟩ := h
  obtain ⟨ep,mem,τ,_,f,_,eq⟩ := Execution.fired_of_action valid seen
  cases e
  · change ep ∈ [(R[15],R[15].actions[0])] at mem
    obtain rfl := List.mem_singleton.mp mem
    obtain ⟨n,value⟩ := f.sorted ⟨"key",.fresh⟩
    change F τ "key" = .fresh n at value
    have shareEq : cls (share (.fresh n)) = cls (share x) := value ▸ (List.cons.inj (congrArg Fact.args eq)).1
    have fr : row "Fr" [cls (.fresh n)] ∈ (R[15].inst E τ).premises :=
      value ▸ (List.mem_map_of_mem (f := Fact.inst E τ) (List.getElem_mem (l := R[15].premises) (n := 0) (by decide)))
    exact sameWeight x n (decide_eq_true (Or.inl (Or.inl ⟨(f.allocated_iff valid cleanFresh fr "HonestPk").mpr
      ⟨R[15].actions[0],.head _,rfl⟩,shareEq ▸ quiet⟩))) shareEq
  · change ep ∈ [(R[17],R[17].actions[0])] at mem
    obtain rfl := List.mem_singleton.mp mem
    obtain ⟨n,value⟩ := f.sorted ⟨"e",.fresh⟩
    change F τ "e" = .fresh n at value
    have shareEq : cls (share (.fresh n)) = cls (share x) := value ▸ (List.cons.inj (congrArg Fact.args eq)).1
    have fr : row "Fr" [cls (.fresh n)] ∈ (R[17].inst E τ).premises :=
      value ▸ (List.mem_map_of_mem (f := Fact.inst E τ) (List.getElem_mem (l := R[17].premises) (n := 0) (by decide)))
    exact sameWeight x n (decide_eq_true (Or.inl (Or.inr ⟨(f.allocated_iff valid cleanFresh fr "HonestEk").mpr
      ⟨R[17].actions[0],.head _,rfl⟩,shareEq ▸ quiet⟩))) shareEq

theorem otherFresh {ex i r σ} (valid : Valid ex) (f : Fire ex i r σ) (v : Var)
    (prem : (⟨"Fr",false,[.var v]⟩ : Fact TheoryTerm) ∈ r.premises)
    (notKey : r.actions.all (fun a => a.name != "HonestPk" && a.name != "HonestEk") = true) :
    networkPublic ex (σ v) := by
  classical
  obtain ⟨n,eq⟩ := f.freshClass valid cleanFresh v prem
  change cls (σ v) = cls (.fresh n) at eq
  have old : row "Fr" [cls (σ v)] ∈ (r.inst E σ).premises := List.mem_map_of_mem (f := Fact.inst E σ) prem
  have fr : row "Fr" [cls (.fresh n)] ∈ (r.inst E σ).premises := eq ▸ old
  have plain : selected ex n = false := by
    apply decide_eq_false
    rintro ((⟨a,_⟩ | ⟨a,_⟩) | unused)
    case inr => exact unused ⟨i,f.within,f.same ▸ fr⟩
    all_goals
      obtain ⟨s,hs,kind⟩ := (f.allocated_iff valid cleanFresh fr _).mp a
      have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp notKey s hs)
      first | exact bne_iff_ne.mp h.1 kind | exact bne_iff_ne.mp h.2 kind
  change Public (view ex (cls (σ v)))
  rw [eq]
  change Public (atom (selected ex n)); rw [plain]; exact atomPublic

theorem disclosedPublic {ex e x} (valid : Valid ex) (key : Issued ex e x) (leak : Seen ex (disclosure e) (publicShare x)) :
    Public (view ex x) := by
  classical
  cases key with
  | @static i τ f =>
    obtain ⟨n,value⟩ := f.sorted ⟨"key",.fresh⟩
    change F τ "key" = .fresh n at value
    have fr : row "Fr" [cls (.fresh n)] ∈ (R[15].inst E τ).premises :=
      value ▸ (List.mem_map_of_mem (f := Fact.inst E τ) (List.getElem_mem (l := R[15].premises) (n := 0) (by decide)))
    rw [← shareClass,value] at leak
    have off : selected ex n = false := by
      apply decide_eq_false
      rintro ((⟨_,quiet⟩ | ⟨other,_⟩) | unused)
      · exact quiet leak
      · obtain ⟨a,h,tag⟩ := (f.allocated_iff valid cleanFresh fr "HonestEk").mp other
        obtain rfl := List.mem_singleton.mp h
        contradiction
      · exact unused ⟨i,f.within,f.same ▸ fr⟩
    rw [value]; change Public (atom (selected ex n)); rw [off]; exact atomPublic
  | @ephemeral i τ f =>
    obtain ⟨n,value⟩ := f.sorted ⟨"e",.fresh⟩
    change F τ "e" = .fresh n at value
    have fr : row "Fr" [cls (.fresh n)] ∈ (R[17].inst E τ).premises :=
      value ▸ (List.mem_map_of_mem (f := Fact.inst E τ) (List.getElem_mem (l := R[17].premises) (n := 0) (by decide)))
    rw [← shareClass,value] at leak
    have off : selected ex n = false := by
      apply decide_eq_false
      rintro ((⟨other,_⟩ | ⟨_,quiet⟩) | unused)
      · obtain ⟨a,h,tag⟩ := (f.allocated_iff valid cleanFresh fr "HonestPk").mp other
        obtain rfl := List.mem_singleton.mp h
        contradiction
      · exact quiet leak
      · exact unused ⟨i,f.within,f.same ▸ fr⟩
    rw [value]; change Public (atom (selected ex n)); rw [off]; exact atomPublic

end secrecy_2_IK.Security
