import Distribution.examples.idbased.BP_IBS_4.IdBasedIBS4Agreement

namespace BP_IBS_4.Signature
open Tamarin.Semantics
noncomputable section

abbrev unary (f : String) (x : C) := MsgE.applySym f [x]
abbrev bin (f : String) (x y : C) := MsgE.applySym f [x,y]
abbrev expQ := bin "exp"
abbrev emQ := bin "em"
abbrev pmQ := bin "pmult"
abbrev mulQ := bin "mult"
abbrev base := cls (lit "P")
abbrev derived (a pk other : C) := unary "KDF" (emQ (pmQ a pk) other)

theorem unaryClass (f : String) (x : M) : unary f (cls x) = cls (.app f [x]) :=
  (Msg.cls_app (E := E) f [x]).symm
theorem binaryClass (f : String) (x y : M) : bin f (cls x) (cls y) = cls (.app f [x,y]) :=
  (Msg.cls_app (E := E) f [x,y]).symm

theorem nestedExp (x a b : C) : expQ (expQ x a) b = expQ x (mulQ a b) := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep x
  obtain ⟨a,rfl⟩ := Quotient.exists_rep a
  obtain ⟨b,rfl⟩ := Quotient.exists_rep b
  change expQ (expQ (cls x) (cls a)) (cls b) = expQ (cls x) (mulQ (cls a) (cls b))
  simp only [expQ,mulQ,binaryClass]
  exact Msg.cls_eq_iff.mpr (EqE.inst (show dhIdentities[0] ∈ E by decide +kernel) (fun k => if k = 0 then x else if k = 1 then a else b))

theorem swapExp (a b : C) : mulQ a b = mulQ b a := by
  obtain ⟨a,rfl⟩ := Quotient.exists_rep a
  obtain ⟨b,rfl⟩ := Quotient.exists_rep b
  change mulQ (cls a) (cls b) = mulQ (cls b) (cls a)
  simp only [mulQ,binaryClass]
  exact Msg.cls_eq_iff.mpr (EqE.inst (show (acEqs "mult")[1] ∈ E by decide +kernel) (fun k => if k = 0 then a else b))

theorem associateExp (a b c : C) : mulQ a (mulQ b c) = mulQ (mulQ a b) c := by
  obtain ⟨a,rfl⟩ := Quotient.exists_rep a
  obtain ⟨b,rfl⟩ := Quotient.exists_rep b
  obtain ⟨c,rfl⟩ := Quotient.exists_rep c
  change mulQ (cls a) (mulQ (cls b) (cls c)) = mulQ (mulQ (cls a) (cls b)) (cls c)
  simp only [mulQ,binaryClass]
  exact Msg.cls_eq_iff.mpr (EqE.inst (show (acEqs "mult")[0] ∈ E by decide +kernel) (fun k => if k = 0 then a else if k = 1 then b else c))

theorem emComm (a b : C) : emQ a b = emQ b a := by
  obtain ⟨a,rfl⟩ := Quotient.exists_rep a
  obtain ⟨b,rfl⟩ := Quotient.exists_rep b
  change emQ (cls a) (cls b) = emQ (cls b) (cls a)
  simp only [emQ,binaryClass]
  exact Msg.cls_eq_iff.mpr (EqE.inst (show emCommutativity ∈ E by decide +kernel) (fun k => if k = 3 then a else b))

theorem keyClass (a b k : M) : cls (key a b k) = derived (cls a) (cls b) (cls k) := by
  unfold key derived pairingArgs
  simp only [← unaryClass,← binaryClass]
  all_goals exact congrArg (unary "KDF") (emComm ..)

theorem bilinear (a x y : C) : emQ (pmQ a x) y = expQ (emQ x y) a := by
  obtain ⟨a,rfl⟩ := Quotient.exists_rep a
  obtain ⟨x,rfl⟩ := Quotient.exists_rep x
  obtain ⟨y,rfl⟩ := Quotient.exists_rep y
  change emQ (pmQ (cls a) (cls x)) (cls y) = expQ (emQ (cls x) (cls y)) (cls a)
  simp only [expQ,emQ,pmQ,binaryClass]
  exact Msg.cls_eq_iff.mpr (EqE.inst (show bpRewriteRules[2] ∈ E by decide +kernel) (fun k => if k = 0 then a else if k = 3 then x else y))

theorem keyExchange (a b master : C) :
    derived a (pmQ master base) (pmQ b base) = derived b (pmQ master base) (pmQ a base) := by
  unfold derived
  congr 1
  simp only [bilinear]
  rw [emComm base (pmQ b base), emComm base (pmQ a base)]
  simp only [bilinear,nestedExp]
  rw [← associateExp b master a,swapExp master a,associateExp b a master,
      swapExp b a,← associateExp a b master,swapExp b master,associateExp]

end
end BP_IBS_4.Signature
