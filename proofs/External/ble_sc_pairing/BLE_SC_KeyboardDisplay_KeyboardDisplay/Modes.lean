import External.ble_sc_pairing.BLE_SC_KeyboardDisplay_KeyboardDisplay.Sources

/-! The pairing methods that cannot end in a commitment. When a device expects the user to type
in the value that it compares (passkey entry, second phase), the value that the user typed in
was shown by a device. That device recorded another capability for its peer, or its request
and response name the capability `'KeyboardDisplay'` where the device that waits records
`'DisplayOnly'`. -/

namespace BLE_SC_JW_NC_PE_OOB.Modes
open Tamarin.Semantics Basics Runs Channel Confirm Sources Flow TupleTags

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/-! Terms. -/

theorem pairParts {A B C D : TheoryTerm} {τ σ : GSubst FV PV}
    (h : cls ((Term.app "pair" [A,B]).inst τ) = cls ((Term.app "pair" [C,D]).inst σ)) :
    cls (A.inst τ) = cls (C.inst σ) ∧ cls (B.inst τ) = cls (D.inst σ) := by
  rw [Term.inst_app,Term.inst_app] at h
  exact parts h

theorem hArg {X Y : TheoryTerm} {τ σ : GSubst FV PV} (sτ : τ.RespectsSorts T.sig) (sσ : σ.RespectsSorts T.sig)
    (dX : X.declared T.sig = true) (dY : Y.declared T.sig = true)
    (same : cls ((Term.app "h" [X]).inst τ) = cls ((Term.app "h" [Y]).inst σ)) : cls (X.inst τ) = cls (Y.inst σ) := by
  rw [Term.inst_app,Term.inst_app] at same
  exact freeArg (by decide) (by show T.sig.hasSym "h" 1 = true; decide) (by show T.sig.hasSym "h" 1 = true; decide)
    same 0 rfl rfl (built τ sτ X dX) (built σ sσ Y dY)

theorem dig4 {a b c d e a' b' c' d' e' : M}
    (h : cls (pair a (pair b (pair c (pair d e)))) = cls (pair a' (pair b' (pair c' (pair d' e'))))) :
    cls d = cls d' :=
  (parts (parts (parts (parts h).2).2).2).1

theorem dig5 {a b c d e f a' b' c' d' e' f' : M}
    (h : cls (pair a (pair b (pair c (pair d (pair e f))))) = cls (pair a' (pair b' (pair c' (pair d' (pair e' f')))))) :
    cls e = cls e' :=
  (parts (parts (parts (parts (parts h).2).2).2).2).1

theorem single {x : Q} {a : String} (h : ∃ l ∈ [Columns.Lit.one a], x = cls l.val) : x = cls (lit a) := by
  obtain ⟨l,hl,e⟩ := h
  obtain rfl := List.mem_singleton.mp hl
  exact e

theorem notNC {x : Q} {a : String} (hx : ∃ l ∈ Columns.nc, x = cls l.val) (ha : x = cls (lit a))
    (h1 : a ≠ "DisplayYesNo") (h2 : a ≠ "KeyboardDisplay") : False := by
  obtain ⟨l,hl,e⟩ := hx
  simp only [Columns.nc,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl
  · exact h1 (litInj _ _ (ha.symm.trans e))
  · exact h2 (litInj _ _ (ha.symm.trans e))

section
variable {ex : Exe} (adm : T.IsAdmissibleTrace ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include adm valid in
/-- The capability that the initiator recorded for its peer. -/
theorem initC6 {j : Nat} {ρ : GSubst FV PV} (f17 : Fired ex j R[17] ρ) {k : Nat} {r : Rule} {σ : GSubst FV PV}
    (fire : Fired ex k r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises) (hn : initPaired.contains p.name = true)
    {t : TheoryTerm} (ht : p.args[6]? = some t) : cls (t.inst σ) = cls (v ρ "IOCapabilityR") :=
  Option.some.inj ((argOf ht σ).symm.trans (initCol6 adm valid f17 fire p hp hn))

include adm valid in
/-- The capability that the responder recorded for its peer. -/
theorem respC2 {j : Nat} {ρ : GSubst FV PV} (f14 : Fired ex j R[14] ρ) {k : Nat} {r : Rule} {σ : GSubst FV PV}
    (fire : Fired ex k r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises) (hn : respStates.contains p.name = true)
    {t : TheoryTerm} (ht : p.args[2]? = some t) : cls (t.inst σ) = cls (v ρ "IOCapabilityI") :=
  Option.some.inj ((argOf ht σ).symm.trans (respCol2 adm valid f14 (ruleMem 14 (by decide)) fire p hp hn))

include valid in
/-- The responder's response names its own capability. -/
theorem respResponse {k : Nat} {r : Rule} {σ : GSubst FV PV} (fire : Fired ex k r σ) (p : Fact TheoryTerm)
    (hp : p ∈ r.premises) (hn : p.name = "ResDSaveReqResPair") {t : TheoryTerm} (ht : p.args[1]? = some t) :
    ∃ a b rest : M, cls (t.inst σ) = cls (pair a (pair b (pair (lit "response") (pair (lit "KeyboardDisplay") rest)))) := by
  obtain ⟨d,hd,τ,_,_,f,e⟩ := fire.origin valid p hp
  rw [hn] at hd
  change d ∈ [(R[14],R[14].conclusions[4]),(R[16],R[16].conclusions[4])] at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl
  · have c := link e 1 (s := .app "pair" [mv "MacAddR",.app "pair" [mv "MacAddI",.app "pair" [.pub "response",
      .app "pair" [mv "IOCapabilityR",.app "pair" [.pub "0",.app "pair" [mv "MITMR",.pub "16"]]]]]]) rfl ht
    obtain ⟨_,π,_,e5⟩ := resDevice valid f R[14].premises[1] (List.getElem_mem ..) rfl rfl
    have cap := link e5 2 (s := .pub "KeyboardDisplay") (t := mv "IOCapabilityR") rfl rfl
    exact ⟨_,_,_,c.symm.trans (pairCongr rfl (pairCongr rfl (pairCongr rfl (pairCongr cap.symm rfl))))⟩
  · exact (Columns.neverFires valid f (by decide)).elim

include adm valid in
/-- The responder's stored request holds the capability that it recorded for the initiator. -/
theorem respRequest {j : Nat} {ρ : GSubst FV PV} (f14 : Fired ex j R[14] ρ) {k : Nat} {r : Rule}
    {σ : GSubst FV PV} (fire : Fired ex k r σ) (p : Fact TheoryTerm)
    (hp : p ∈ r.premises) (hn : p.name = "ResDSaveReqResPair") {t : TheoryTerm} (ht : p.args[0]? = some t) :
    ∃ a b c rest : M, cls (t.inst σ) = cls (pair a (pair b (pair c (pair (lit "Req") (pair (v ρ "IOCapabilityI") rest))))) := by
  obtain ⟨d,hd,τ,_,_,f,e⟩ := fire.origin valid p hp
  rw [hn] at hd
  change d ∈ [(R[14],R[14].conclusions[4]),(R[16],R[16].conclusions[4])] at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl
  · have c := link e 0 (s := .app "pair" [mv "MacAddI",.app "pair" [mv "MacAddR",.app "pair" [mv "InitD",
      .app "pair" [.pub "Req",.app "pair" [mv "IOCapabilityI",.app "pair" [mv "OOBflagI",
      .app "pair" [mv "MITMI",mv "KeySizeInit"]]]]]]]) rfl ht
    obtain rfl := responseOnce adm valid f f14
    have same := sameConclusionAt f f14 1 (by decide) (by decide)
    have cap := link same 2 (s := mv "IOCapabilityI") (t := mv "IOCapabilityI") rfl rfl
    exact ⟨_,_,_,_,c.symm.trans (pairCongr rfl (pairCongr rfl (pairCongr rfl (pairCongr rfl
      (pairCongr cap rfl)))))⟩
  · exact (Columns.neverFires valid f (by decide)).elim

include valid in
/-- The initiator's stored response holds the capability that it recorded for the responder. -/
theorem initResponse {k : Nat} {r : Rule} {σ : GSubst FV PV} (fire : Fired ex k r σ) (p : Fact TheoryTerm)
    (hp : p ∈ r.premises) (hn : p.name = "InitDSaveReqResPair") {t : TheoryTerm} (ht : p.args[1]? = some t) :
    ∃ j ρ, Fired ex j R[17] ρ ∧ ∃ a b rest : M,
      cls (t.inst σ) = cls (pair a (pair b (pair (lit "response") (pair (v ρ "IOCapabilityR") rest)))) := by
  obtain ⟨d,hd,τ,j,_,f,e⟩ := fire.origin valid p hp
  rw [hn] at hd
  change d ∈ [(R[17],R[17].conclusions[2])] at hd
  obtain rfl := List.mem_singleton.mp hd
  have c := link e 1 (s := .app "pair" [mv "MacAddR",.app "pair" [mv "MacAddI",.app "pair" [.pub "response",
    .app "pair" [mv "IOCapabilityR",.app "pair" [mv "OOBflagR",.app "pair" [mv "MITMR",mv "KeySizeRes"]]]]]]) rfl ht
  exact ⟨j,τ,f,_,_,_,c.symm⟩

include valid in
/-- The initiator's stored request names its own capability. -/
theorem initRequest {k : Nat} {r : Rule} {σ : GSubst FV PV} (fire : Fired ex k r σ) (p : Fact TheoryTerm)
    (hp : p ∈ r.premises) (hn : p.name = "InitDSaveReqResPair") {t : TheoryTerm} (ht : p.args[0]? = some t) :
    ∃ a b c rest : M, cls (t.inst σ) = cls (pair a (pair b (pair c (pair (lit "Req") (pair (lit "KeyboardDisplay") rest))))) := by
  obtain ⟨d,hd,τ,_,_,f,e⟩ := fire.origin valid p hp
  rw [hn] at hd
  change d ∈ [(R[17],R[17].conclusions[2])] at hd
  obtain rfl := List.mem_singleton.mp hd
  have c := link e 0 (s := mv "request") rfl ht
  obtain ⟨d',hd',π,_,_,f',e'⟩ := f.origin valid R[17].premises[2] (List.getElem_mem ..)
  change d' ∈ [(R[13],R[13].conclusions[3]),(R[15],R[15].conclusions[3])] at hd'
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd'
  rcases hd' with rfl | rfl
  · have c' := link e' 0 (s := .app "pair" [mv "MacAddI",.app "pair" [mv "MacAddR",.app "pair" [mv "InitD",
      .app "pair" [.pub "Req",.app "pair" [mv "IOCapabilityI",.app "pair" [.pub "0",
      .app "pair" [mv "MITMI",.pub "16"]]]]]]]) (t := mv "request") rfl rfl
    obtain ⟨d'',hd'',κ,_,_,f'',e''⟩ := f'.origin valid R[13].premises[0] (List.getElem_mem ..)
    change d'' ∈ [(R[12],R[12].conclusions[0])] at hd''
    obtain rfl := List.mem_singleton.mp hd''
    have c'' := link e'' 2 (s := mv "IOCapabilityI") (t := mv "IOCapabilityI") rfl rfl
    obtain ⟨_,μ,_,e4⟩ := initDevice valid f'' R[12].premises[1] (List.getElem_mem ..) rfl rfl
    have cap := link e4 2 (s := .pub "KeyboardDisplay") (t := mv "IOCapabilityI") rfl rfl
    exact ⟨_,_,_,_,c.symm.trans (c'.symm.trans (pairCongr rfl (pairCongr rfl (pairCongr rfl (pairCongr rfl
      (pairCongr (c''.symm.trans cap.symm) rfl))))))⟩
  · exact (Columns.neverFires valid f' (by decide)).elim

include adm valid in
/-- The initiator never accepts a typed-in value in the second phase of passkey entry. -/
theorem initPEi {k : Nat} {σ : GSubst FV PV} (f : Fired ex k R[108] σ) : False := by
  have eqA := checked adm valid f R[108].actions[0] (List.getElem_mem ..) (mv "DR")
    (.app "h" [.app "pair" [mv "ra",.app "pair" [mv "request",mv "response"]]]) (by decide) (by decide) rfl
  have hh : HValue (cls ((mv "DR").inst σ)) := ⟨_,by rw [eqA,Term.inst_app]; rfl⟩
  obtain ⟨_,ρ,f17⟩ := pairedAnchor valid f R[108].premises[0] (List.getElem_mem ..) (by decide)
  have c6 := initC6 adm valid f17 f R[108].premises[0] (List.getElem_mem ..) (by decide) (t := mv "IOCapabilityR") rfl
  have dOnly := single (Columns.value valid f R[108].premises[0] (List.getElem_mem ..)
    (e := ("PE_InitDWaitInput2",6,[.one "DisplayOnly"])) (by decide) rfl (t := mv "IOCapabilityR") rfl)
  have capD : cls (v ρ "IOCapabilityR") = cls (lit "DisplayOnly") := c6.symm.trans dOnly
  -- A responder's display: its response names `'KeyboardDisplay'` where the initiator recorded `'DisplayOnly'`.
  have viaResponse {τ : GSubst FV PV} (sτ : τ.RespectsSorts T.sig) {g : Fact TheoryTerm} {k' : Nat} {r' : Rule}
      (fr : Fired ex k' r' τ) (hg : g ∈ r'.premises) (gn : g.name = "ResDSaveReqResPair")
      (same : cls ((mv "response").inst τ) = cls ((mv "response").inst σ)) (gr : g.args[1]? = some (mv "response")) :
      False := by
    obtain ⟨a,b,rest,hR⟩ := respResponse valid fr g hg gn gr
    obtain ⟨_,ρ',f17',a',b',rest',hI⟩ := initResponse valid f R[108].premises[2] (List.getElem_mem ..) rfl
      (t := mv "response") rfl
    have c6' := initC6 adm valid f17' f R[108].premises[0] (List.getElem_mem ..) (by decide)
      (t := mv "IOCapabilityR") rfl
    have := dig4 (hR.symm.trans (same.trans hI))
    exact absurd (litInj _ _ (this.trans (c6'.symm.trans dOnly))) (by decide)
  rcases inputSource valid f R[108].premises[1] (List.getElem_mem ..) rfl (tagHolds rfl σ) (argOf rfl σ) hh with
    ⟨j,τ,_,g,s⟩ | ⟨j,τ,_,g,s⟩ | ⟨j,τ,_,g,s⟩ | ⟨j,τ,_,g,s⟩
  · have c := initC6 adm valid f17 g R[94].premises[0] (List.getElem_mem ..) (by decide) (t := .pub "KeyboardOnly") rfl
    exact absurd (litInj _ _ (c.trans capD)) (by decide)
  · rw [argOf (p := R[103].conclusions[0]) (k := 3) rfl τ] at s
    have hx := pairParts (pairParts (hArg g.sorted f.sorted (by decide) (by decide) ((Option.some.inj s).trans eqA))).2
    exact viaResponse g.sorted g (List.getElem_mem (l := R[103].premises) (n := 1) (by decide)) rfl hx.2 rfl
  · rw [argOf (p := R[61].conclusions[0]) (k := 3) rfl τ] at s
    have hx := pairParts (pairParts (hArg g.sorted f.sorted (by decide) (by decide) ((Option.some.inj s).trans eqA))).2
    exact viaResponse g.sorted g (List.getElem_mem (l := R[61].premises) (n := 2) (by decide)) rfl hx.2 rfl
  · have c := initC6 adm valid f17 g R[62].premises[0] (List.getElem_mem ..) (by decide) (t := mv "IOCapabilityR") rfl
    have nc := Columns.value valid g R[62].premises[0] (List.getElem_mem ..)
      (e := ("NC_State_Init_Displayed",6,Columns.nc)) (by decide) rfl (t := mv "IOCapabilityR") rfl
    exact notNC nc (c.trans capD) (by decide) (by decide)

include adm valid in
/-- The responder never accepts a typed-in value in the second phase of passkey entry. -/
theorem respPEi {k : Nat} {σ : GSubst FV PV} (f : Fired ex k R[109] σ) : False := by
  have eqA := checked adm valid f R[109].actions[0] (List.getElem_mem ..) (mv "DI")
    (.app "h" [.app "pair" [mv "rb",.app "pair" [mv "request",mv "response"]]]) (by decide) (by decide) rfl
  have hh : HValue (cls ((mv "DI").inst σ)) := ⟨_,by rw [eqA,Term.inst_app]; rfl⟩
  obtain ⟨_,ρ,f14⟩ := respAnchor valid f R[109].premises[0] (List.getElem_mem ..) (by decide)
  have c2 := respC2 adm valid f14 f R[109].premises[0] (List.getElem_mem ..) (by decide) (t := mv "IOCapabilityI") rfl
  have dOnly := single (Columns.value valid f R[109].premises[0] (List.getElem_mem ..)
    (e := ("PE_ResDWaitInput2",2,[.one "DisplayOnly"])) (by decide) rfl (t := mv "IOCapabilityI") rfl)
  have capD : cls (v ρ "IOCapabilityI") = cls (lit "DisplayOnly") := c2.symm.trans dOnly
  -- An initiator's display: its request names `'KeyboardDisplay'` where the responder recorded `'DisplayOnly'`.
  have viaRequest {τ : GSubst FV PV} {g : Fact TheoryTerm} {k' : Nat} {r' : Rule}
      (fr : Fired ex k' r' τ) (hg : g ∈ r'.premises) (gn : g.name = "InitDSaveReqResPair")
      (same : cls ((mv "request").inst τ) = cls ((mv "request").inst σ)) (gr : g.args[0]? = some (mv "request")) :
      False := by
    obtain ⟨a,b,c,rest,hI⟩ := initRequest valid fr g hg gn gr
    obtain ⟨a',b',c',rest',hR⟩ := respRequest adm valid f14 f R[109].premises[2] (List.getElem_mem ..) rfl
      (t := mv "request") rfl
    have := dig5 (hI.symm.trans (same.trans hR))
    exact absurd (litInj _ _ (this.trans capD)) (by decide)
  rcases inputSource valid f R[109].premises[1] (List.getElem_mem ..) rfl (tagHolds rfl σ) (argOf rfl σ) hh with
    ⟨j,τ,_,g,s⟩ | ⟨j,τ,_,g,s⟩ | ⟨j,τ,_,g,s⟩ | ⟨j,τ,_,g,s⟩
  · rw [argOf (p := R[94].conclusions[0]) (k := 3) rfl τ] at s
    have hx := pairParts (pairParts (hArg g.sorted f.sorted (by decide) (by decide) ((Option.some.inj s).trans eqA))).2
    exact viaRequest g (List.getElem_mem (l := R[94].premises) (n := 1) (by decide)) rfl hx.1 rfl
  · have c := respC2 adm valid f14 g R[103].premises[0] (List.getElem_mem ..) (by decide) (t := .pub "KeyboardOnly") rfl
    exact absurd (litInj _ _ (c.trans capD)) (by decide)
  · have c := respC2 adm valid f14 g R[61].premises[0] (List.getElem_mem ..) (by decide) (t := mv "IOCapabilityI") rfl
    have nc := Columns.value valid g R[61].premises[0] (List.getElem_mem ..)
      (e := ("NC_State_Res_Displayed",2,Columns.nc)) (by decide) rfl (t := mv "IOCapabilityI") rfl
    exact notNC nc (c.trans capD) (by decide) (by decide)
  · rw [argOf (p := R[62].conclusions[0]) (k := 3) rfl τ] at s
    have hx := pairParts (pairParts (hArg g.sorted f.sorted (by decide) (by decide) ((Option.some.inj s).trans eqA))).2
    exact viaRequest g (List.getElem_mem (l := R[62].premises) (n := 2) (by decide)) rfl hx.1 rfl

/-! The network never learns a MAC over the initiator's displayed passkey that names a capability
other than `'KeyboardDisplay'`. -/

theorem viewPair (ex : Exe) (a b : M) :
    Network.view ex (cls (pair a b)) = Network.pairV (Network.view ex (cls a)) (Network.view ex (cls b)) := by
  change Network.operation "pair" ((Network.model (Network.selected ex)).evalList [a,b]) = _
  rw [EquationModel.evalList_eq_map]
  exact Network.pairOp "pair" rfl _ _

theorem viewF6 (ex : Exe) (a0 a1 a2 a3 a4 a5 a6 : M) :
    Network.view ex (cls (.app "f6" [a0,a1,a2,a3,a4,a5,a6])) =
      if Network.kdOf (Network.view ex (cls a4)) then Network.zero
      else Network.atom (Network.marked (Network.view ex (cls a3))) := by
  change Network.operation "f6" ((Network.model (Network.selected ex)).evalList [a0,a1,a2,a3,a4,a5,a6]) = _
  rw [EquationModel.evalList_eq_map]
  rfl

include adm valid in
theorem passkeyHidden {k : Nat} {σ : GSubst FV PV} (θ : Fired ex k R[129] σ) {n : FV}
    (hra : cls ((mv "ra").inst σ) = cls (.fresh n)) (sel : Network.selected ex n = true)
    (hcap : cls ((mv "IOCapabilityR").inst σ) = cls (lit "KeyboardOnly")) : False := by
  have eqA := checked adm valid θ R[129].actions[0] (List.getElem_mem ..) (mv "Eb")
    (.app "f6" [mv "MacKeyI",mv "Nb",.var ⟨"Na",.fresh⟩,mv "ra",mv "IOCapabilityR",mv "MacAddR",mv "MacAddI"])
    (by decide) (by decide) rfl
  have safeIn := θ.premise_invariant valid (Network.safe ex) (Network.step valid) R[129].premises[1]
    (List.getElem_mem ..)
  have pubIn := safeIn.1 (cls ((Term.app "pair" [mv "MacAddR",.app "pair" [mv "MacAddI",mv "Eb"]]).inst σ)) (by
    rw [Exposure.select_inst]
    exact List.mem_map_of_mem (by decide))
  change Network.Public (Network.view ex (cls (pair (v σ "MacAddR") (pair (v σ "MacAddI") (v σ "Eb"))))) at pubIn
  rw [viewPair,viewPair] at pubIn
  have pubEb : Network.Public (Network.view ex (cls (v σ "Eb"))) := fun p => pubIn (true :: true :: p)
  change cls (v σ "Eb") = cls (.app "f6" [v σ "MacKeyI",v σ "Nb",fr σ "Na",v σ "ra",v σ "IOCapabilityR",
    v σ "MacAddR",v σ "MacAddI"]) at eqA
  rw [eqA,viewF6] at pubEb
  have k4 : Network.kdOf (Network.view ex (cls (v σ "IOCapabilityR"))) = false := by
    rw [show cls (v σ "IOCapabilityR") = cls (lit "KeyboardOnly") from hcap]
    change decide ("KeyboardOnly".toUTF8 = "KeyboardDisplay".toUTF8) = false
    exact decide_eq_false (fun h => absurd (String.toByteArray_inj.mp h) (by decide))
  have m3 : Network.marked (Network.view ex (cls (v σ "ra"))) = true := by
    rw [show cls (v σ "ra") = cls (.fresh n) from hra]
    exact sel
  have := pubEb []
  rw [k4,m3] at this
  exact Bool.noConfusion this

include adm valid in
/-- The initiator never finishes the second phase of passkey entry as the displaying device: the
responder is `'KeyboardDisplay'`, so only the network could compute the expected MAC. -/
theorem initPEd {k j2 : Nat} {σ π π2 : GSubst FV PV} (θ : Fired ex k R[129] σ)
    (e1 : R[127].conclusions[1].inst E π = R[129].premises[0].inst E σ) (g : Fired ex j2 R[94] π2)
    (e2 : R[94].conclusions[1].inst E π2 = R[127].premises[1].inst E π) : False := by
  have hcap := ((link e2 6 (s := .pub "KeyboardOnly") (t := mv "IOCapabilityR") rfl rfl).trans
    (link e1 6 (s := mv "IOCapabilityR") (t := mv "IOCapabilityR") rfl rfl)).symm
  have ra1 := (link e2 12 (s := mv "ra") (t := mv "ra") rfl rfl).trans (link e1 12 (s := mv "ra") (t := mv "ra") rfl rfl)
  obtain ⟨d,hd,π3,_,_,g91,e3⟩ := g.origin valid R[94].premises[0] (List.getElem_mem ..)
  change d ∈ [(R[91],R[91].conclusions[0])] at hd
  obtain rfl := List.mem_singleton.mp hd
  have ra3 := link e3 12 (s := mv "ra") (t := mv "ra") rfl rfl
  obtain ⟨d,hd,π4,_,_,g89,e4⟩ := g91.origin valid R[91].premises[0] (List.getElem_mem ..)
  change d ∈ [(R[89],R[89].conclusions[1])] at hd
  obtain rfl := List.mem_singleton.mp hd
  have ra4 := link e4 12 (s := mv "ra") (t := mv "ra") rfl rfl
  obtain ⟨d,hd,π5,_,_,g87,e5⟩ := g89.origin valid R[89].premises[0] (List.getElem_mem ..)
  change d ∈ [(R[87],R[87].conclusions[1])] at hd
  obtain rfl := List.mem_singleton.mp hd
  have ra5 := link e5 12 (s := mv "ra") (t := mv "ra") rfl rfl
  obtain ⟨d,hd,π6,_,_,g6,e6⟩ := g87.origin valid R[87].premises[0] (List.getElem_mem ..)
  change d ∈ [(R[84],R[84].conclusions[0]),(R[85],R[85].conclusions[0])] at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl
  · obtain ⟨_,ρ,f17⟩ := pairedAnchor valid g R[94].premises[0] (List.getElem_mem ..) (by decide)
    have c := initC6 adm valid f17 g R[94].premises[0] (List.getElem_mem ..) (by decide) (t := .pub "KeyboardOnly") rfl
    have c' := initC6 adm valid f17 g6 R[84].premises[0] (List.getElem_mem ..) (by decide) (t := mv "IOCapabilityR") rfl
    have dOnly := single (Columns.value valid g6 R[84].premises[0] (List.getElem_mem ..)
      (e := ("PE_InitDWaitInput1",6,[.one "DisplayOnly"])) (by decide) rfl (t := mv "IOCapabilityR") rfl)
    exact absurd (litInj _ _ (c.trans (c'.symm.trans dOnly))) (by decide)
  · have r6 := link e6 12 (s := .var ⟨"r",.fresh⟩) (t := mv "ra") rfl rfl
    obtain ⟨d,hd,π7,_,_,g7,e7⟩ := g6.origin valid R[85].premises[0] (List.getElem_mem ..)
    change d ∈ [(R[65],R[65].conclusions[1]),(R[66],R[66].conclusions[1]),(R[67],R[67].conclusions[1]),
      (R[68],R[68].conclusions[1])] at hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact Network.neverFires valid g7 (by decide)
    · exact Network.neverFires valid g7 (by decide)
    · have r7 := link e7 12 (s := .var ⟨"r",.fresh⟩) (t := .var ⟨"r",.fresh⟩) rfl rfl
      obtain ⟨n,value⟩ := g7.sorted ⟨"r",.fresh⟩
      have fresh : (⟨"Fr",false,[cls (.fresh n)]⟩ : GFact FV PV E) ∈ (R[67].inst E π7).premises := by
        rw [← value]
        exact List.mem_map_of_mem (List.getElem_mem (l := R[67].premises) (n := 1) (by decide))
      have sel : Network.selected ex n = true := by
        unfold Network.selected
        exact @decide_eq_true _ (Classical.propDecidable _)
          ((g7.allocatedWith_iff valid clean fresh "PE_InitDDisplayed1").mpr ⟨R[67].conclusions[1],List.getElem_mem ..,rfl⟩)
      have rv : cls ((Term.var ⟨"r",.fresh⟩ : TheoryTerm).inst π7) = cls (.fresh n) := by
        rw [Term.inst_var,value]
      have hra := ra1.symm.trans (ra3.symm.trans (ra4.symm.trans (ra5.symm.trans (r6.symm.trans (r7.symm.trans rv)))))
      exact passkeyHidden adm valid θ hra sel hcap
    · exact Network.neverFires valid g7 (by decide)

include valid in
theorem initJW (noJW : ∀ t, ¬ ex.trace.actionOccursAt (row "InitDJW" []) t) {j : Nat} {π : GSubst FV PV}
    (g : Fired ex j R[50] π) : False := by
  obtain ⟨d,hd,_,_,_,g48,_⟩ := g.origin valid R[50].premises[0] (List.getElem_mem ..)
  change d ∈ [(R[48],R[48].conclusions[0])] at hd
  obtain rfl := List.mem_singleton.mp hd
  obtain ⟨d,hd,_,_,_,g',_⟩ := g48.origin valid R[48].premises[0] (List.getElem_mem ..)
  change d ∈ [(R[22],R[22].conclusions[1]),(R[35],R[35].conclusions[1]),(R[36],R[36].conclusions[1]),(R[37],R[37].conclusions[1]),(R[38],R[38].conclusions[1]),(R[39],R[39].conclusions[1]),(R[40],R[40].conclusions[1]),(R[41],R[41].conclusions[1]),(R[42],R[42].conclusions[1]),(R[43],R[43].conclusions[1]),(R[44],R[44].conclusions[1]),(R[45],R[45].conclusions[1]),(R[46],R[46].conclusions[1])] at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact noJW _ ((g'.firingAt valid).action _ (List.getElem_mem (n := 0) (by decide)))

include valid in
theorem resJW (noJW : ∀ t, ¬ ex.trace.actionOccursAt (row "ResDJW" []) t) {j : Nat} {π : GSubst FV PV}
    (g : Fired ex j R[49] π) : False := by
  obtain ⟨d,hd,_,_,_,g47,_⟩ := g.origin valid R[49].premises[0] (List.getElem_mem ..)
  change d ∈ [(R[47],R[47].conclusions[1])] at hd
  obtain rfl := List.mem_singleton.mp hd
  obtain ⟨d,hd,_,_,_,g',_⟩ := g47.origin valid R[47].premises[0] (List.getElem_mem ..)
  change d ∈ [(R[21],R[21].conclusions[1]),(R[23],R[23].conclusions[1]),(R[24],R[24].conclusions[1]),(R[25],R[25].conclusions[1]),(R[26],R[26].conclusions[1]),(R[27],R[27].conclusions[1]),(R[28],R[28].conclusions[1]),(R[29],R[29].conclusions[1]),(R[30],R[30].conclusions[1]),(R[31],R[31].conclusions[1]),(R[32],R[32].conclusions[1]),(R[33],R[33].conclusions[1]),(R[34],R[34].conclusions[1])] at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact noJW _ ((g'.firingAt valid).action _ (List.getElem_mem (n := 0) (by decide)))

include adm valid in
/-- Without Just Works, the initiator commits only after numeric comparison. -/
theorem initFinish (noJW : ∀ t, ¬ ex.trace.actionOccursAt (row "InitDJW" []) t)
    {k : Nat} {σ : GSubst FV PV} (θ : Fired ex k R[129] σ) :
    ∃ j π, j < k ∧ Fired ex j R[127] π ∧ R[127].conclusions[1].inst E π = R[129].premises[0].inst E σ ∧
    ∃ j' π', j' < j ∧ Fired ex j' R[64] π' ∧ R[64].conclusions[0].inst E π' = R[127].premises[1].inst E π := by
  obtain ⟨d,hd,π,j,lt,f127,e1⟩ := θ.origin valid R[129].premises[0] (List.getElem_mem ..)
  change d ∈ [(R[127],R[127].conclusions[1])] at hd
  obtain rfl := List.mem_singleton.mp hd
  refine ⟨j,π,lt,f127,e1,?_⟩
  obtain ⟨d,hd,π2,j2,lt2,g,e2⟩ := f127.origin valid R[127].premises[1] (List.getElem_mem ..)
  change d ∈ [(R[50],R[50].conclusions[0]),(R[64],R[64].conclusions[0]),(R[92],R[92].conclusions[1]),
    (R[93],R[93].conclusions[1]),(R[94],R[94].conclusions[1]),(R[95],R[95].conclusions[1]),
    (R[108],R[108].conclusions[0]),(R[110],R[110].conclusions[0]),(R[126],R[126].conclusions[0])] at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (initJW valid noJW g).elim
  · exact ⟨j2,π2,lt2,g,e2⟩
  · exact (Network.neverFires valid g (by decide)).elim
  · exact (Network.neverFires valid g (by decide)).elim
  · exact (initPEd adm valid θ e1 g e2).elim
  · exact (Network.neverFires valid g (by decide)).elim
  · exact (initPEi adm valid g).elim
  · exact (Network.neverFires valid g (by decide)).elim
  · exact (Columns.neverFires valid g (by decide)).elim

include adm valid in
/-- Without Just Works, the responder commits after numeric comparison or after displaying the
passkey to a peer that it recorded as `'KeyboardOnly'`. -/
theorem resFinish (noJW : ∀ t, ¬ ex.trace.actionOccursAt (row "ResDJW" []) t)
    {k : Nat} {τ : GSubst FV PV} (ρ : Fired ex k R[128] τ) :
    (∃ j π, j < k ∧ Fired ex j R[63] π ∧ R[63].conclusions[0].inst E π = R[128].premises[1].inst E τ) ∨
    (∃ j π, Fired ex j R[103] π) := by
  obtain ⟨d,hd,π,j,lt,g,e⟩ := ρ.origin valid R[128].premises[1] (List.getElem_mem ..)
  change d ∈ [(R[49],R[49].conclusions[0]),(R[63],R[63].conclusions[0]),(R[100],R[100].conclusions[1]),
    (R[101],R[101].conclusions[1]),(R[102],R[102].conclusions[1]),(R[103],R[103].conclusions[1]),
    (R[109],R[109].conclusions[0]),(R[111],R[111].conclusions[0]),(R[125],R[125].conclusions[1])] at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (resJW valid noJW g).elim
  · exact .inl ⟨j,π,lt,g,e⟩
  · exact (Network.neverFires valid g (by decide)).elim
  · exact (Network.neverFires valid g (by decide)).elim
  · exact (Network.neverFires valid g (by decide)).elim
  · exact .inr ⟨j,π,g⟩
  · exact (respPEi adm valid g).elim
  · exact (Network.neverFires valid g (by decide)).elim
  · exact (Columns.neverFires valid g (by decide)).elim

end

end BLE_SC_JW_NC_PE_OOB.Modes
