import External.ble_sc_pairing.BLE_SC_KeyboardDisplay_KeyboardDisplay.Modes

/-! The user's step that took the initiator's second value of numeric comparison. Either the user
compared it with the responder's second value, or the user typed it into a responder that waits
for a passkey from a `'DisplayOnly'` initiator. -/

namespace BLE_SC_JW_NC_PE_OOB.UserStep
open Tamarin.Semantics Basics Runs Channel Confirm Sources Flow Modes TupleTags
open scoped Classical

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def dcFreeTag : Option TheoryTerm → Bool
  | some (.app f [.pub l,_]) => f == "pair" && l != "DisplayConfirm"
  | _ => false

/-- The value that a display fact shows. -/
abbrev shown (c : Fact TheoryTerm) : TheoryTerm := c.args[3]?.getD (.pub "")

def dcFree (p : Fact TheoryTerm) : Bool := p.persistent || p.name != "In_A" || dcFreeTag p.args[0]?

theorem goodCheck : ∀ n (h : n < rules.length), n ≠ 112 → n ≠ 116 → n ≠ 117 → rules[n].premises.all dcFree = true := by
  decide +kernel

theorem dcFreeSound {p : Fact TheoryTerm} (h : dcFree p = true) (lin : p.persistent = false) (d : Q)
    (σ : GSubst FV PV) : Gd d (p.inst E σ) = false := by
  unfold dcFree at h
  rw [lin,Bool.false_or] at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact gOff d σ p (by simpa using h)
  · unfold dcFreeTag at h
    split at h
    · rename_i g l rest heq
      simp only [Bool.and_eq_true,bne_iff_ne,ne_eq,beq_iff_eq] at h
      obtain ⟨rfl,h1⟩ := h
      exact gOther d σ p heq h1
    · contradiction

theorem argsCol {a b : Fact TheoryTerm} {τ σ : GSubst FV PV} (e : (a.inst E τ).args = (b.inst E σ).args) (k : Nat)
    {s t : TheoryTerm} (hs : a.args[k]? = some s) (ht : b.args[k]? = some t) : cls (s.inst τ) = cls (t.inst σ) := by
  have := congrArg (·[k]?) e
  rw [argOf hs,argOf ht] at this
  exact Option.some.inj this

/-- The responder recorded `'DisplayOnly'` for the initiator. -/
def DisplayOnlyPeer (ex : Exe) : Prop :=
  ∃ j κ r, ∃ p ∈ r.premises, Fired ex j r κ ∧ respStates.contains p.name = true ∧ p.args[2]? = some (.pub "DisplayOnly")

section
variable {ex : Exe} (adm : T.IsAdmissibleTrace ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include adm valid in
/-- A state of the responder never names the initiator device. -/
theorem resNotI {j : Nat} {ρ : GSubst FV PV} (f4 : Fired ex j R[4] ρ) {k : Nat} {r : Rule} {τ : GSubst FV PV}
    (fire : Fired ex k r τ) (p : Fact TheoryTerm) (hp : p ∈ r.premises) (hn : respStates.contains p.name = true)
    {t : TheoryTerm} (ht : p.args[0]? = some t) : cls (t.inst τ) ≠ cls (pv ρ "D") := by
  obtain ⟨_,_,f14⟩ := respAnchor valid fire p hp hn
  obtain ⟨_,π,f5,_⟩ := resDevice valid f14 R[14].premises[1] (List.getElem_mem ..) rfl rfl
  have c := respCol0 adm valid f5 f14 (ruleMem 14 (by decide)) fire p hp hn
  rw [argOf ht τ] at c
  exact fun h => namesDiffer adm valid f4 f5 (h.symm.trans (Option.some.inj c))

include adm valid in
/-- A value of the initiator for confirmation that is not a `g2` value is its second value. -/
theorem initValue {j : Nat} {ρ : GSubst FV PV} (f4 : Fired ex j R[4] ρ) {a : Nat} {π : GSubst FV PV}
    (f62 : Fired ex a R[62] π) {k : Nat} {r : Rule} {σ : GSubst FV PV} (fire : Fired ex k r σ) (p : Fact TheoryTerm)
    (hp : p ∈ r.premises) (hn : p.name = "In_A") (tagged : (tag "DisplayConfirm").holds (p.inst E σ).args)
    {s u : TheoryTerm} (hs : p.args[1]? = some s) (hu : p.args[3]? = some u)
    (hd : cls (s.inst σ) = cls (pv ρ "D")) (hg : ¬ G2 (cls (u.inst σ))) :
    cls (u.inst σ) = cls ((shown R[62].conclusions[0]).inst π) := by
  obtain ⟨j',τ,_,(⟨g,e⟩ | ⟨g,e⟩)⟩ := dcSource valid fire p hp hn tagged (argOf hu σ) hg
  · exact absurd ((argsCol e 1 (s := mv "ResD") rfl hs).trans hd)
      (resNotI adm valid f4 g R[61].premises[0] (List.getElem_mem ..) (by decide) rfl)
  · obtain rfl := initCut adm valid 6 (by decide) g f62 (by decide) (by decide)
    have same := sameConclusionAt g f62 0 (by decide) (by decide)
    exact (argsCol e 3 rfl hu).symm.trans (link same 3 rfl rfl)

include adm valid in
/-- A request for input of the initiator comes from a run in which the initiator recorded
`'DisplayOnly'`; one of the responder comes from a run in which the responder recorded it. -/
theorem askSource {j : Nat} {ρ : GSubst FV PV} (f17 : Fired ex j R[17] ρ)
    (ncI : ∃ l ∈ Columns.nc, cls (v ρ "IOCapabilityR") = cls l.val) {k : Nat} {r : Rule} {σ : GSubst FV PV}
    (fire : Fired ex k r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises) (hn : p.name = "In_A")
    (tagged : (tag "AskforInput").holds (p.inst E σ).args) : DisplayOnlyPeer ex := by
  obtain ⟨ep,mem,τ,j,_,f,_⟩ := transmit valid fire p hp hn "AskforInput" tagged
  change ep ∈ [(R[69],R[69].conclusions[0]),(R[70],R[70].conclusions[0]),(R[71],R[71].conclusions[0]),
    (R[72],R[72].conclusions[0]),(R[73],R[73].conclusions[0]),(R[78],R[78].conclusions[0]),
    (R[79],R[79].conclusions[0]),(R[80],R[80].conclusions[0]),(R[81],R[81].conclusions[0]),
    (R[82],R[82].conclusions[0]),(R[96],R[96].conclusions[0]),(R[97],R[97].conclusions[0]),
    (R[98],R[98].conclusions[0]),(R[99],R[99].conclusions[0]),(R[104],R[104].conclusions[0]),
    (R[105],R[105].conclusions[0]),(R[106],R[106].conclusions[0]),(R[107],R[107].conclusions[0])] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  have initSide {r' : Rule} (g : Fired ex j r' τ) (q : Fact TheoryTerm) (hq : q ∈ r'.premises)
      (qn : initPaired.contains q.name = true) (qc : q.args[6]? = some (.pub "DisplayOnly")) : DisplayOnlyPeer ex := by
    have c := initC6 adm valid f17 g q hq qn qc
    exact (notNC ncI c.symm (by decide) (by decide)).elim
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  all_goals first
    | exact (Network.neverFires valid f (by decide)).elim
    | exact initSide f _ (List.getElem_mem (n := 0) (by decide)) (by decide) rfl
    | exact ⟨j,τ,_,_,List.getElem_mem (n := 0) (by decide),f,by decide,rfl⟩

include adm valid in
/-- The user's step that took the initiator's second value. -/
theorem userStep {j : Nat} {ρ : GSubst FV PV} (f4 : Fired ex j R[4] ρ) {a b : Nat} {π π' : GSubst FV PV}
    (f62 : Fired ex a R[62] π) (f64 : Fired ex b R[64] π') :
    (∃ j' τ, Fired ex j' R[61] τ ∧
      cls ((shown R[61].conclusions[0]).inst τ) =
      cls ((shown R[62].conclusions[0]).inst π)) ∨ DisplayOnlyPeer ex := by
  obtain ⟨u,r,σ,hr,fu,p,hp,lin,good⟩ := confirmed adm valid f4 f62 f64
  obtain ⟨_,ρ17,f17⟩ := pairedAnchor valid f62 R[62].premises[0] (List.getElem_mem ..) (by decide)
  have ncI : ∃ l ∈ Columns.nc, cls (v ρ17 "IOCapabilityR") = cls l.val := by
    have c := initC6 adm valid f17 f62 R[62].premises[0] (List.getElem_mem ..) (by decide) (t := mv "IOCapabilityR") rfl
    obtain ⟨l,hl,e⟩ := Columns.value valid f62 R[62].premises[0] (List.getElem_mem ..)
      (e := ("NC_State_Init_Displayed",6,Columns.nc)) (by decide) rfl (t := mv "IOCapabilityR") rfl
    exact ⟨l,hl,c.symm.trans e⟩
  obtain ⟨n,hn,rfl⟩ := List.getElem_of_mem hr
  by_cases h112 : n = 112
  · subst h112
    have fu : Fired ex u R[112] σ := fu
    -- The user compared the initiator's value with the value of the other premise.
    have other (q q' : Fact TheoryTerm) (hq : q ∈ R[112].premises) (hq' : q' ∈ R[112].premises)
        (qn : q.name = "In_A") (qn' : q'.name = "In_A") (qt : q.args[0]? = some tagDCT)
        (qt' : q'.args[0]? = some tagDCT) {s s' : TheoryTerm} (hs : q.args[1]? = some s)
        (hs' : q'.args[1]? = some s')
        (pairing : cls (s.inst σ) = cls (pv ρ "D") → cls (s'.inst σ) = cls (pv ρ "D") → False)
        (qm : q.args[3]? = some (mv "m")) (qm' : q'.args[3]? = some (mv "m"))
        (g : Gd (cls (pv ρ "D")) (q.inst E σ) = true) :
        (∃ j' τ, Fired ex j' R[61] τ ∧
          cls ((shown R[61].conclusions[0]).inst τ) =
          cls ((shown R[62].conclusions[0]).inst π)) ∨ DisplayOnlyPeer ex := by
      rw [gDC _ σ q qn qt hs qm] at g
      obtain ⟨hd,hg⟩ := of_decide_eq_true g
      have hI := initValue adm valid f4 f62 fu q hq qn (tagHolds qt σ) hs qm hd hg
      obtain ⟨j',τ,_,(⟨g',e⟩ | ⟨g',e⟩)⟩ := dcSource valid fu q' hq' qn' (tagHolds qt' σ) (argOf qm' σ) hg
      · exact .inl ⟨j',τ,g',(argsCol e 3 rfl qm').trans hI⟩
      · exfalso
        have i0 := initCol0 adm valid f4 g' R[62].premises[0] (List.getElem_mem ..) (by decide)
        rw [argOf (t := mv "InitD") rfl τ] at i0
        exact pairing hd ((argsCol e 1 (s := mv "InitD") rfl hs').symm.trans (Option.some.inj i0))
    have hp : p ∈ [R[112].premises[0],R[112].premises[1],R[112].premises[2],R[112].premises[3]] := hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact absurd lin (by decide)
    · exact absurd lin (by decide)
    · exact other R[112].premises[2] R[112].premises[3] (List.getElem_mem ..) (List.getElem_mem ..) rfl rfl rfl rfl (s := mv "D1") (s' := mv "D2")
        rfl rfl (fun h1 h2 => pairingApart adm valid f4 fu R[112].premises[1] (List.getElem_mem ..) rfl
          (a := mv "D1") (b := mv "D2") rfl rfl h1 h2) rfl rfl good
    · exact other R[112].premises[3] R[112].premises[2] (List.getElem_mem ..) (List.getElem_mem ..) rfl rfl rfl rfl (s := mv "D2") (s' := mv "D1")
        rfl rfl (fun h2 h1 => pairingApart adm valid f4 fu R[112].premises[1] (List.getElem_mem ..) rfl
          (a := mv "D1") (b := mv "D2") rfl rfl h1 h2) rfl rfl good
  by_cases h116 : n = 116
  · subst h116
    have fu : Fired ex u R[116] σ := fu
    exact .inr (askSource adm valid f17 ncI fu R[116].premises[2] (List.getElem_mem ..) rfl (tagHolds rfl σ))
  by_cases h117 : n = 117
  · subst h117
    have fu : Fired ex u R[117] σ := fu
    exact .inr (askSource adm valid f17 ncI fu R[117].premises[3] (List.getElem_mem ..) rfl (tagHolds rfl σ))
  have := dcFreeSound (List.all_eq_true.mp (goodCheck n hn h112 h116 h117) p hp) lin (cls (pv ρ "D")) σ
  rw [this] at good
  contradiction

end

end BLE_SC_JW_NC_PE_OOB.UserStep
