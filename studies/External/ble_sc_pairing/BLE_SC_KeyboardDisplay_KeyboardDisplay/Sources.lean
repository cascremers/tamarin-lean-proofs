import External.ble_sc_pairing.BLE_SC_KeyboardDisplay_KeyboardDisplay.Confirm

/-! Where the values on the user's channel come from. A value that the user confirms or types
in was shown by a device. The `h` values are those of the second display of numeric comparison
(rules 61 and 62) and of the second display of passkey entry (rules 94 and 103). -/

namespace BLE_SC_JW_NC_PE_OOB.Sources
open Tamarin.Semantics Basics Runs Channel Confirm TupleTags

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/-- The fact `c` of a step of rule `r` before step `k` shows the value `y`. -/
def Shows (ex : Exe) (k : Nat) (r : Rule) (c : Fact TheoryTerm) (y : Q) : Prop :=
  ∃ j τ, j < k ∧ Fired ex j r τ ∧ (c.inst E τ).args[3]? = some y

def HValue (y : Q) : Prop := ∃ z : M, y = cls (.app "h" [z])

theorem hNotG2' {y : Q} (h : HValue y) : ¬ G2 y := by
  obtain ⟨z,rfl⟩ := h
  rintro ⟨a,b,c,e,h⟩
  exact freeHeads (f := "h") (g := "g2") (by decide) (by decide) (by show T.sig.hasSym "h" 1 = true; decide)
    (by show T.sig.hasSym "g2" 4 = true; decide) (by decide) h

theorem tagHoldsCls {g : GFact FV PV E} {label : String} {rest : M}
    (h : g.args[0]? = some (cls (pair (lit label) rest))) : (tag label).holds g.args := by
  unfold Tag.holds
  change Option.map (field [.left]) g.args[0]? = _
  rw [h]
  simp only [Option.map_some,Option.some.injEq]
  exact fstPair _ _

section
variable {ex : Exe} (adm : T.IsAdmissibleTrace ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)

/-- A fresh value is not an `h` value. -/
theorem notFresh {j : Nat} {r : Rule} {τ : GSubst FV PV} (f : Fired ex j r τ) (c : Fact TheoryTerm) {s : String}
    (hc : c.args[3]? = some (.var ⟨s,.fresh⟩)) {y : Q} (hy : (c.inst E τ).args[3]? = some y) (hh : HValue y) :
    False := by
  rw [argOf hc τ] at hy
  obtain ⟨n,value⟩ := f.sorted ⟨s,.fresh⟩
  obtain ⟨z,rfl⟩ := hh
  have eq := Option.some.inj hy
  change cls (τ ⟨s,.fresh⟩) = _ at eq
  rw [value] at eq
  exact freshNe n (f := "h") (by decide) [z] (by show T.sig.hasSym "h" 1 = true; decide) eq

/-- A `g2` value is not one that the user's step took as a value that is not a `g2` value. -/
theorem notG2 {τ : GSubst FV PV} (c : Fact TheoryTerm) {a b d e : TheoryTerm}
    (hc : c.args[3]? = some (.app "g2" [a,b,d,e])) {y : Q} (hy : (c.inst E τ).args[3]? = some y) (hg : ¬ G2 y) :
    False := by
  rw [argOf hc τ] at hy
  exact hg (Option.some.inj hy ▸ g2Is a b d e τ)

include valid in
/-- A value displayed for confirmation that is not a `g2` value is the second value of numeric
comparison. -/
theorem dcSource {k : Nat} {r : Rule} {σ : GSubst FV PV} (fire : Fired ex k r σ) (p : Fact TheoryTerm)
    (hp : p ∈ r.premises) (hn : p.name = "In_A") (tagged : (tag "DisplayConfirm").holds (p.inst E σ).args)
    {y : Q} (hy : (p.inst E σ).args[3]? = some y) (hg : ¬ G2 y) :
    ∃ j τ, j < k ∧ ((Fired ex j R[61] τ ∧ (R[61].conclusions[0].inst E τ).args = (p.inst E σ).args) ∨
      (Fired ex j R[62] τ ∧ (R[62].conclusions[0].inst E τ).args = (p.inst E σ).args)) := by
  obtain ⟨ep,mem,τ,j,lt,f,e⟩ := transmit valid fire p hp hn "DisplayConfirm" tagged
  have hy' : (ep.2.inst E τ).args[3]? = some y := by rw [e]; exact hy
  change ep ∈ [(R[59],R[59].conclusions[1]),(R[60],R[60].conclusions[0]),(R[61],R[61].conclusions[0]),
    (R[62],R[62].conclusions[0])] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact (notG2 (τ := τ) R[59].conclusions[1] rfl hy' hg).elim
  · exact (notG2 (τ := τ) R[60].conclusions[0] rfl hy' hg).elim
  · exact ⟨j,τ,lt,.inl ⟨f,e⟩⟩
  · exact ⟨j,τ,lt,.inr ⟨f,e⟩⟩

include valid in
/-- A displayed `h` value is the second passkey display of a device. -/
theorem displaySource {k : Nat} {r : Rule} {σ : GSubst FV PV} (fire : Fired ex k r σ) (p : Fact TheoryTerm)
    (hp : p ∈ r.premises) (hn : p.name = "In_A") (tagged : (tag "Display").holds (p.inst E σ).args)
    {y : Q} (hy : (p.inst E σ).args[3]? = some y) (hh : HValue y) :
    Shows ex k R[94] R[94].conclusions[0] y ∨ Shows ex k R[103] R[103].conclusions[0] y := by
  obtain ⟨ep,mem,τ,j,lt,f,e⟩ := transmit valid fire p hp hn "Display" tagged
  have hy' : (ep.2.inst E τ).args[3]? = some y := by rw [e]; exact hy
  change ep ∈ [(R[65],R[65].conclusions[0]),(R[66],R[66].conclusions[0]),(R[67],R[67].conclusions[0]),
    (R[68],R[68].conclusions[0]),(R[74],R[74].conclusions[0]),(R[75],R[75].conclusions[0]),
    (R[76],R[76].conclusions[0]),(R[77],R[77].conclusions[0]),(R[92],R[92].conclusions[0]),
    (R[93],R[93].conclusions[0]),(R[94],R[94].conclusions[0]),(R[95],R[95].conclusions[0]),
    (R[100],R[100].conclusions[0]),(R[101],R[101].conclusions[0]),(R[102],R[102].conclusions[0]),
    (R[103],R[103].conclusions[0])] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact (notFresh f _ rfl hy' hh).elim
    | exact (Network.neverFires valid f (by decide)).elim
    | exact .inl ⟨j,τ,lt,f,hy'⟩
    | exact .inr ⟨j,τ,lt,f,hy'⟩

include valid in
/-- An `h` value that the user typed in was displayed by a device: on its second display of
passkey entry or of numeric comparison. -/
theorem inputSource {k : Nat} {r : Rule} {σ : GSubst FV PV} (fire : Fired ex k r σ) (p : Fact TheoryTerm)
    (hp : p ∈ r.premises) (hn : p.name = "In_A") (tagged : (tag "Input").holds (p.inst E σ).args)
    {y : Q} (hy : (p.inst E σ).args[3]? = some y) (hh : HValue y) :
    Shows ex k R[94] R[94].conclusions[0] y ∨ Shows ex k R[103] R[103].conclusions[0] y ∨
    Shows ex k R[61] R[61].conclusions[0] y ∨ Shows ex k R[62] R[62].conclusions[0] y := by
  obtain ⟨ep,mem,τ,j,lt,f,e⟩ := transmit valid fire p hp hn "Input" tagged
  have hy' : (ep.2.inst E τ).args[3]? = some y := by rw [e]; exact hy
  change ep ∈ [(R[113],R[113].conclusions[0]),(R[113],R[113].conclusions[1]),(R[114],R[114].conclusions[0]),
    (R[115],R[115].conclusions[0]),(R[116],R[116].conclusions[0]),(R[117],R[117].conclusions[1])] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  have later {a : Nat} (h : a < j) : a < k := by omega
  have display (q : Fact TheoryTerm) (hq : q ∈ ep.1.premises) (hqn : q.name = "In_A")
      (qt : (tag "Display").holds (q.inst E τ).args) (same : (q.inst E τ).args[3]? = some y) :
      Shows ex k R[94] R[94].conclusions[0] y ∨ Shows ex k R[103] R[103].conclusions[0] y ∨
      Shows ex k R[61] R[61].conclusions[0] y ∨ Shows ex k R[62] R[62].conclusions[0] y := by
    rcases displaySource valid f q hq hqn qt same hh with ⟨a,π,la,g,s⟩ | ⟨a,π,la,g,s⟩
    · exact .inl ⟨a,π,later la,g,s⟩
    · exact .inr (.inl ⟨a,π,later la,g,s⟩)
  have confirm (q : Fact TheoryTerm) (hq : q ∈ ep.1.premises) (hqn : q.name = "In_A")
      (qt : (tag "DisplayConfirm").holds (q.inst E τ).args) (same : (q.inst E τ).args[3]? = some y) :
      Shows ex k R[94] R[94].conclusions[0] y ∨ Shows ex k R[103] R[103].conclusions[0] y ∨
      Shows ex k R[61] R[61].conclusions[0] y ∨ Shows ex k R[62] R[62].conclusions[0] y := by
    obtain ⟨a,π,la,(⟨g,s⟩ | ⟨g,s⟩)⟩ := dcSource valid f q hq hqn qt same (hNotG2' hh)
    · exact .inr (.inr (.inl ⟨a,π,later la,g,by rw [s]; exact same⟩))
    · exact .inr (.inr (.inr ⟨a,π,later la,g,by rw [s]; exact same⟩))
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (notFresh f _ rfl hy' hh).elim
  · exact (notFresh f _ rfl hy' hh).elim
  · apply display R[114].premises[2] (List.getElem_mem ..) rfl (tagHolds rfl τ)
    rw [argOf (t := .var ⟨"m",.msg⟩) rfl τ]
    rwa [argOf (t := .var ⟨"m",.msg⟩) rfl τ] at hy'
  · apply display R[115].premises[3] (List.getElem_mem ..) rfl (tagHolds rfl τ)
    rw [argOf (t := .var ⟨"m",.msg⟩) rfl τ]
    rwa [argOf (t := .var ⟨"m",.msg⟩) rfl τ] at hy'
  · apply confirm R[116].premises[3] (List.getElem_mem ..) rfl (tagHolds rfl τ)
    rw [argOf (t := .var ⟨"m",.msg⟩) rfl τ]
    rwa [argOf (t := .var ⟨"m",.msg⟩) rfl τ] at hy'
  · apply confirm R[117].premises[2] (List.getElem_mem ..) rfl (tagHolds rfl τ)
    rw [argOf (t := .var ⟨"m",.msg⟩) rfl τ]
    rwa [argOf (t := .var ⟨"m",.msg⟩) rfl τ] at hy'

end

end BLE_SC_JW_NC_PE_OOB.Sources
