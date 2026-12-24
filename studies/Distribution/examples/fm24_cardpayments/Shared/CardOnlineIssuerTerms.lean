import Distribution.examples.fm24_cardpayments.onlineAuthorized.models_n_proofs.C8_LocalAuth_CopyIAD_NoCVM_Low.ReplayModel
import TamarinDyLean.ProtocolProofs.ExecutionInvariant
import TamarinDyLean.ProtocolProofs.ExposureAlgebra
import TamarinDyLean.ProtocolProofs.QuotientApplication

namespace C8_LocalAuth_CopyIAD_NoCVM_Low.IssuerSafety
open Tamarin.Semantics
noncomputable section

abbrev E := deep.sig.equations
abbrev M := Msg FV PV
abbrev C := MsgE FV PV E
abbrev cls (x : M) := Msg.cls E x
abbrev GS := GSubst FV PV
abbrev V (σ : GS) (s : String) := σ ⟨s,.msg⟩
abbrev F (σ : GS) (s : String) := σ ⟨s,.fresh⟩
abbrev lit (s : String) : M := .pub s.toUTF8
abbrev allRules := deep.protocolAndDeductionRules
/-- Order of the rules shared with the online-authorized model. -/
abbrev R := allRules.filter (·.name != "Terminal_Commits_TC_C8")
abbrev Exe := Execution FV PV E
abbrev Valid (ex : Exe) := ex.Valid deep.sig allRules
abbrev Fire (ex : Exe) (i : Nat) (r : Rule) (σ : GS) := Execution.Fired deep ex i r σ
abbrev bin (f : String) (x y : C) := MsgE.applySym f [x,y]
abbrev uno (f : String) (x : C) := MsgE.applySym f [x]
abbrev pair := bin "pair"
abbrev first := uno "fst"
abbrev rest := uno "snd"
abbrev one := cls (lit "1")
abbrev two := cls (lit "2")
abbrev copyTag := cls (lit "CopyIAD")
abbrev noIad := cls (lit "0000")

theorem binClass (f : String) (x y : M) : cls (.app f [x,y]) = bin f (cls x) (cls y) := Msg.cls_app (E := E) f [x,y]
theorem unoClass (f : String) (x : M) : cls (.app f [x]) = uno f (cls x) := Msg.cls_app (E := E) f [x]

theorem firstPair (x y : C) : first (pair x y) = x := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep x
  obtain ⟨y,rfl⟩ := Quotient.exists_rep y
  change uno "fst" (bin "pair" (cls x) (cls y)) = cls x
  rw [← binClass,← unoClass]
  exact Msg.cls_eq_iff.mpr (EqE.inst (List.getElem_mem (l := E) (n := 0) (by decide)) (fun k => if k = 0 then x else y))

theorem restPair (x y : C) : rest (pair x y) = y := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep x
  obtain ⟨y,rfl⟩ := Quotient.exists_rep y
  change uno "snd" (bin "pair" (cls x) (cls y)) = cls y
  rw [← binClass,← unoClass]
  exact Msg.cls_eq_iff.mpr (EqE.inst (List.getElem_mem (l := E) (n := 1) (by decide)) (fun k => if k = 0 then x else y))

theorem pairEq {a b c d : C} (h : pair a b = pair c d) : a = c ∧ b = d := by
  exact ⟨by simpa only [firstPair] using congrArg first h,by simpa only [restPair] using congrArg rest h⟩

theorem publicApart (x y : PV) (different : x ≠ y) : cls (.pub x) ≠ cls (.pub y) := by
  let model : EquationModel FV PV Exposure.Bits :=
    { Exposure.model 0 with pub := fun s _ => s == y }
  have ok : model.Respects E := by
    intro e mem σ
    repeat' first
      | exact (List.not_mem_nil mem).elim
      | obtain rfl | mem := List.mem_cons.mp mem
    all_goals first | rfl | funext p
    all_goals first
      | rfl
      | apply Bool.xor_comm
      | apply Eq.symm; apply Bool.xor_assoc
      | apply Bool.xor_self
      | apply Bool.xor_false
      | apply Exposure.bitCancelRight
      | apply Exposure.bitCancelLeft
      | apply Exposure.bitCancelMiddle
  intro eq
  have bad := congrFun (congrArg (model.onClass ok) eq) []
  change (x == y) = (y == y) at bad
  exact different (beq_iff_eq.mp (bad.trans (beq_self_eq_true y)))

theorem oneNeTwo : one ≠ two := publicApart _ _ (by decide +kernel)

abbrev transaction (pan aip cvm x atc ac iad aid : C) :=
  pair pan (pair aip (pair cvm (pair x (pair atc (pair ac (pair iad aid))))))
abbrev txAip (t : C) := first (rest t)
abbrev txX (t : C) := first (rest (rest (rest t)))
abbrev txAtc (t : C) := first (rest (rest (rest (rest t))))
abbrev txAc (t : C) := first (rest (rest (rest (rest (rest t)))))
abbrev txIad (t : C) := first (rest (rest (rest (rest (rest (rest t))))))
abbrev mac (mk atc x aip iad : C) := bin "MAC" (bin "f" mk atc) (pair x (pair aip (pair atc iad)))

def expected (mk tx : C) : C := by
  classical
  exact mac mk (txAtc tx) (txX tx) (txAip tx) (if rest (txAip tx) = copyTag then rest (txIad tx) else noIad)

theorem expectedCopy (mk pan a cvm x atc ac d auth aid : C) :
    expected mk (transaction pan (pair a copyTag) cvm x atc ac (pair d auth) aid) = mac mk atc x (pair a copyTag) auth := by
  classical
  simp only [expected,txAtc,txX,txAip,txIad,transaction,firstPair,restPair,ite_true]

theorem expectedPlain (mk pan aip cvm x atc ac d aid : C) (h : rest aip ≠ copyTag) :
    expected mk (transaction pan aip cvm x atc ac d aid) = mac mk atc x aip noIad := by
  classical
  simp only [expected,txAtc,txX,txAip,txIad,transaction,firstPair,restPair,ite_eq_right h]

/-- Every card creation consumes its unique fresh PAN. The third premise of
that same step identifies the master key for the card. -/
def Binding (ex : Exe) (pan mk : C) := ∃ (i : Nat) (hi : i < ex.seq.length),
  ⟨"Fr",false,[pan]⟩ ∈ ex.seq[i].1.premises ∧ ex.seq[i].1.premises[2]?.map Fact.args = some [mk]

theorem freshUnique {ex : Exe} (valid : Valid ex) (x : C) {i j : Nat} (hi : i < ex.seq.length) (hj : j < ex.seq.length)
    (a : ⟨"Fr",false,[x]⟩ ∈ ex.seq[i].1.premises) (b : ⟨"Fr",false,[x]⟩ ∈ ex.seq[j].1.premises) : i = j :=
  ex.fresh_consumers_unique valid
    (fun r hr p hp => bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp
      (show allRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true by decide +kernel) r hr) p hp)) x hi hj a b

theorem bindingUnique {ex : Exe} (valid : Valid ex) {pan x y : C} (a : Binding ex pan x) (b : Binding ex pan y) : x = y := by
  obtain ⟨i,hi,ai,xi⟩ := a
  obtain ⟨j,hj,bj,yj⟩ := b
  obtain rfl := freshUnique valid pan hi hj ai bj
  exact (List.cons.inj (Option.some.inj (xi.symm.trans yj))).1

def Approved (ex : Exe) (t : C) := ∃ m, Binding ex (first t) m ∧ txAc t = expected m t

theorem neqAt {ex : Exe} (valid : Valid ex) (adm : deep.IsAdmissibleTrace ex.trace) (θ : Valuation FV PV)
    (sorted : θ.RespectsSorts deep.sig) {i r σ} (f : Fire ex i r σ) {p : Fact TheoryTerm}
    (mem : p ∈ r.actions) {x y : M} (built : Msg.Built deep.sig x) (act : p.inst E σ = ⟨"NEq",false,[cls x,cls y]⟩) :
    cls x ≠ cls y := by
  intro eq
  have seen := (f.firingAt valid).action p mem
  rw [act,← eq] at seen
  exact adm.2 deep.restrictions[1] (List.getElem_mem ..) θ sorted x built _ seen

end
end C8_LocalAuth_CopyIAD_NoCVM_Low.IssuerSafety
