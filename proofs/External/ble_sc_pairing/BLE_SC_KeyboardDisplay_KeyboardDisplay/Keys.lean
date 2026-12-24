import External.ble_sc_pairing.BLE_SC_KeyboardDisplay_KeyboardDisplay.Reveal
import External.ble_sc_pairing.BLE_SC_KeyboardDisplay_KeyboardDisplay.Agreement

/-! Facts about the long-term keys. The two devices' MAC addresses differ, a long-term key
determines the Diffie-Hellman key, the nonces and the key size it was derived from, and two
steps that state `FSecAuthLTK` for one key in both directions, under the agreements `A5` and
`A6`, give an initiator's check and a responder's final step with that key. -/

namespace BLE_SC_JW_NC_PE_OOB.Keys
open Tamarin.Semantics Basics Runs Flow Confirm Modes Secrecy Agreement
open scoped Classical

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/-! Views of applications. -/

section Views
variable {ex : Exe} {nm am : FV → Bool}

theorem viewOf (f : FunctionSymbolName) (xs : List M) :
    view ex nm am (cls (.app f xs)) = operation f (xs.map (fun a => view ex nm am (cls a))) := by
  change operation f ((model (skSel ex) nm am).evalList xs) = _
  rw [EquationModel.evalList_eq_map]
  rfl

theorem viewPairOf (a b : M) : view ex nm am (cls (pair a b)) = pairV (view ex nm am (cls a)) (view ex nm am (cls b)) := by
  rw [viewOf]; rfl
theorem viewExp (a b : M) :
    view ex nm am (cls (.app "exp" [a,b])) = power (view ex nm am (cls a)) (view ex nm am (cls b)) := by
  rw [viewOf]; rfl
theorem viewFst (a : M) : view ex nm am (cls (.app "fst" [a])) = fun p => view ex nm am (cls a) (false :: p) := by
  rw [viewOf]; rfl
theorem viewSnd (a : M) : view ex nm am (cls (.app "snd" [a])) = fun p => view ex nm am (cls a) (true :: p) := by
  rw [viewOf]; rfl
theorem viewF4 (a b n c : M) :
    view ex nm am (cls (.app "f4" [a,b,n,c])) = commit (view ex nm am (cls a)) (view ex nm am (cls n)) := by
  rw [viewOf]; rfl
theorem viewF5 (k a b c d : M) : view ex nm am (cls (.app "f5" [k,a,b,c,d])) = combine (view ex nm am (cls k)) := by
  rw [viewOf]; rfl
theorem viewF6 (k a b c cap d e : M) :
    view ex nm am (cls (.app "f6" [k,a,b,c,cap,d,e])) =
      if (view ex nm am (cls cap) []).kd then zero else combine (view ex nm am (cls k)) := by
  rw [viewOf]; rfl
theorem viewResize (x s : M) :
    view ex nm am (cls (.app "resize" [x,s])) = if (view ex nm am (cls s) []).seven then zero else view ex nm am (cls x) := by
  rw [viewOf]; rfl

theorem notSeven (c : String) (h : c ≠ "7") : (view ex nm am (cls (lit c)) []).seven = false :=
  decide_eq_false (fun e => h (String.toByteArray_inj.mp e))

theorem notKD (c : String) (h : c ≠ "KeyboardDisplay") : (view ex nm am (cls (lit c)) []).kd = false :=
  decide_eq_false (fun e => h (String.toByteArray_inj.mp e))

/-- The power of a value by a device secret looks one step further into the value. -/
theorem powerSk {x y : View} (hy : Sk y) (d : Fin 3) : (power x y []).obs d = (x []).obs (d + 1) := by
  unfold Sk at hy
  simp only [power,hy]

/-- A selected column of a premise. -/
theorem selectAt {cols : Exposure.Columns} {f : Fact TheoryTerm} {ks : List Nat} (hl : cols.lookup f.name = some ks)
    {k : Nat} (hk : k ∈ ks) {t : TheoryTerm} (ht : f.args[k]? = some t) (σ : GSubst FV PV) :
    cls (t.inst σ) ∈ Exposure.select cols (f.inst E σ) := by
  rw [Exposure.select_inst]
  refine List.mem_map.mpr ⟨t,?_,rfl⟩
  unfold Exposure.select
  rw [hl]
  exact List.mem_filterMap.mpr ⟨k,hk,ht⟩

end Views

/-! The long-term key determines its arguments. -/

theorem sndStuck (args : List DY.Bytes) :
    Tamarin.app T.sig "snd" [Tamarin.node "f5" args] = Tamarin.node "snd" [Tamarin.node "f5" args] := by
  unfold Tamarin.app
  simp only [show T.sig.multiset = false from rfl,show T.sig.dh = true from rfl,show T.sig.xor = false from rfl]
  simp (config := {decide := true}) only [↓reduceIte]
  have e : T.sig.rules = [⟨.app "fst" [.app "pair" [.var 0,.var 1]],.var 0⟩,⟨.app "snd" [.app "pair" [.var 0,.var 1]],.var 1⟩,
    ⟨.app "sdec" [.app "senc" [.var 0,.var 1],.var 1],.var 0⟩] := by decide
  rw [e]
  simp [Tamarin.Semantics.Equation.rewrite?,Tamarin.matchEquationTerms,Tamarin.matchEquationTerm,Tamarin.view_node,List.findSome?]
  rfl

theorem vlSndF5 {xs : List M} (hx : xs.length = 5) :
    TamarinDyLean.vl T.sig id (.app "snd" [.app "f5" xs]) =
      Tamarin.node "snd" [Tamarin.node "f5" (xs.map (TamarinDyLean.vl T.sig id))] := by
  have d1 : T.sig.hasSym "snd" [Term.app "f5" xs].length = true := by show T.sig.hasSym "snd" 1 = true; decide
  have d5 : T.sig.hasSym "f5" xs.length = true := by rw [hx]; show T.sig.hasSym "f5" 5 = true; decide
  rw [TamarinDyLean.vl_app sigOK.natsyms d1,List.map_singleton,TamarinDyLean.vl_app sigOK.natsyms d5,
    TamarinDyLean.app_of_freeSym T.sig (f := "f5") (by decide),sndStuck]

theorem vlF5 {xs : List M} (hx : xs.length = 5) :
    TamarinDyLean.vl T.sig id (.app "f5" xs) = Tamarin.node "f5" (xs.map (TamarinDyLean.vl T.sig id)) := by
  have d5 : T.sig.hasSym "f5" xs.length = true := by rw [hx]; show T.sig.hasSym "f5" 5 = true; decide
  rw [TamarinDyLean.vl_app sigOK.natsyms d5,TamarinDyLean.app_of_freeSym T.sig (f := "f5") (by decide)]

theorem sndF5 {xs ys : List M} (hx : xs.length = 5) (hy : ys.length = 5)
    (bx : Msg.Built T.sig (Term.app "f5" xs : M)) (byy : Msg.Built T.sig (Term.app "f5" ys : M))
    (same : cls (.app "snd" [.app "f5" xs]) = cls (.app "snd" [.app "f5" ys])) :
    cls (.app "f5" xs) = cls (.app "f5" ys) := by
  have values := sigOK.respects TamarinDyLean.inj_id same
  rw [vlSndF5 hx,vlSndF5 hy] at values
  have inner := (Tamarin.node_inj values).2
  simp only [List.cons.injEq,and_true] at inner
  apply (TamarinDyLean.vl_eq_iff sigOK TamarinDyLean.inj_id bx byy).mp
  rw [vlF5 hx,vlF5 hy]
  exact inner

theorem ltkParts {π τ : GSubst FV PV} (sπ : π.RespectsSorts T.sig) (sτ : τ.RespectsSorts T.sig)
    (same : cls (ltkIT.inst π) = cls (ltkRT.inst τ)) :
    cls (v π "DHKeyI") = cls (v τ "DHKeyR") ∧ cls (fr π "Na") = cls (v τ "Na") ∧
    cls (v π "Nb") = cls (fr τ "Nb") ∧ cls (v π "KeySizeRes") = cls (v τ "KeySizeInit") := by
  have bπ := built π sπ (.app "f5" [mv "DHKeyI",fv "Na",mv "Nb",mv "MacAddI",mv "MacAddR"]) (by decide)
  have bτ := built τ sτ (.app "f5" [mv "DHKeyR",mv "Na",fv "Nb",mv "MacAddI",mv "MacAddR"]) (by decide)
  have sπ' := built π sπ (.app "snd" [.app "f5" [mv "DHKeyI",fv "Na",mv "Nb",mv "MacAddI",mv "MacAddR"]]) (by decide)
  have sτ' := built τ sτ (.app "snd" [.app "f5" [mv "DHKeyR",mv "Na",fv "Nb",mv "MacAddI",mv "MacAddR"]]) (by decide)
  have kπ := built π sπ (mv "KeySizeRes") (by decide)
  have kτ := built τ sτ (mv "KeySizeInit") (by decide)
  change Msg.Built T.sig (.app "f5" [v π "DHKeyI",fr π "Na",v π "Nb",v π "MacAddI",v π "MacAddR"]) at bπ
  change Msg.Built T.sig (.app "f5" [v τ "DHKeyR",v τ "Na",fr τ "Nb",v τ "MacAddI",v τ "MacAddR"]) at bτ
  change Msg.Built T.sig (.app "snd" [.app "f5" [v π "DHKeyI",fr π "Na",v π "Nb",v π "MacAddI",v π "MacAddR"]]) at sπ'
  change Msg.Built T.sig (.app "snd" [.app "f5" [v τ "DHKeyR",v τ "Na",fr τ "Nb",v τ "MacAddI",v τ "MacAddR"]]) at sτ'
  change Msg.Built T.sig (v π "KeySizeRes") at kπ
  change Msg.Built T.sig (v τ "KeySizeInit") at kτ
  change cls (.app "resize" [.app "snd" [.app "f5" [v π "DHKeyI",fr π "Na",v π "Nb",v π "MacAddI",v π "MacAddR"]],
    v π "KeySizeRes"]) = cls (.app "resize" [.app "snd" [.app "f5" [v τ "DHKeyR",v τ "Na",fr τ "Nb",v τ "MacAddI",
    v τ "MacAddR"]],v τ "KeySizeInit"]) at same
  have s2 : T.sig.hasSym "resize" 2 = true := by decide
  have inner := freeArg (by decide) s2 s2 same 0 rfl rfl sπ' sτ'
  have ks := freeArg (by decide) s2 s2 same 1 rfl rfl kπ kτ
  have f5 := sndF5 rfl rfl bπ bτ inner
  have s5 : T.sig.hasSym "f5" 5 = true := by decide
  have k1 := freeArg (by decide) s5 s5 f5 0 rfl rfl (built π sπ (mv "DHKeyI") (by decide)) (built τ sτ (mv "DHKeyR") (by decide))
  have k2 := freeArg (by decide) s5 s5 f5 1 rfl rfl (built π sπ (fv "Na") (by decide)) (built τ sτ (mv "Na") (by decide))
  have k3 := freeArg (by decide) s5 s5 f5 2 rfl rfl (built π sπ (mv "Nb") (by decide)) (built τ sτ (fv "Nb") (by decide))
  exact ⟨k1,k2,k3,ks⟩

/-! The two devices' addresses. -/

theorem initCol1Check : rules.all (constantCheck initStates 1 (fun r => srcW "OneInitOneResD" r.actions == 1)) = true := by
  decide +kernel
theorem respCol5Check : rules.all (constantCheck respStates 5 (fun r => srcW "AFResDOnlyOneThread" r.actions == 1)) = true := by
  decide +kernel

section
variable {ex : Exe} (adm : T.IsAdmissibleTrace ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include adm valid in
/-- The initiator's states name the initiator device's address. -/
theorem initCol1 {j : Nat} {ρ : GSubst FV PV} (f4 : Fired ex j R[4] ρ) {i : Nat} {r : Rule} {σ : GSubst FV PV}
    (fire : Fired ex i r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises) (hn : initStates.contains p.name = true) :
    (p.inst E σ).args[1]? = some (cls (fr ρ "MacAdd")) := by
  apply constant valid initStates 1 _ _ initCol1Check _ fire p hp hn
  intro i r σ _ src fire f hf hfn
  obtain ⟨π,scan⟩ := scanOf valid fire (beq_iff_eq.mp src)
  rw [sourceValue (r := R[12]) (x := ⟨"MacAddI",.msg⟩) (by decide +kernel) fire scan hf hfn]
  obtain ⟨k,τ,fk,ek⟩ := initDevice valid scan R[12].premises[1] (List.getElem_mem ..) rfl rfl
  obtain rfl := initOnce adm valid fk f4
  have device := sameConclusionAt fk f4 0 (by decide) (by decide)
  have := (colEq ek (argOf (k := 1) (t := .var ⟨"MacAdd",.fresh⟩) rfl τ)
    (argOf (k := 1) (t := .var ⟨"MacAddI",.msg⟩) rfl π)).symm.trans
    (colEq device (argOf (k := 1) (t := .var ⟨"MacAdd",.fresh⟩) rfl τ) (argOf (k := 1) (t := .var ⟨"MacAdd",.fresh⟩) rfl ρ))
  exact congrArg some this

include adm valid in
/-- The responder's states name the responder device's address. -/
theorem respCol5 {j : Nat} {ρ : GSubst FV PV} (f5 : Fired ex j R[5] ρ) {j' : Nat} {π : GSubst FV PV}
    (f14 : Fired ex j' R[14] π) {i : Nat} {r : Rule} {σ : GSubst FV PV}
    (fire : Fired ex i r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises) (hn : respStates.contains p.name = true) :
    (p.inst E σ).args[5]? = some (cls (fr ρ "MacAdd")) := by
  apply constant valid respStates 5 _ _ respCol5Check _ fire p hp hn
  intro i r σ hr src fire f hf hfn
  obtain rfl := threadOnce adm valid hr (ruleMem 14 (by decide)) fire f14 (beq_iff_eq.mp src) (by decide +kernel)
  rw [sourceValue (r := R[14]) (x := ⟨"MacAddR",.msg⟩) (by decide +kernel) fire f14 hf hfn]
  obtain ⟨k,τ,fk,ek⟩ := resDevice valid f14 R[14].premises[1] (List.getElem_mem ..) rfl rfl
  obtain rfl := resOnce adm valid fk f5
  have device := sameConclusionAt fk f5 0 (by decide) (by decide)
  have := (colEq ek (argOf (k := 1) (t := .var ⟨"MacAdd",.fresh⟩) rfl τ)
    (argOf (k := 1) (t := .var ⟨"MacAddR",.msg⟩) rfl π)).symm.trans
    (colEq device (argOf (k := 1) (t := .var ⟨"MacAdd",.fresh⟩) rfl τ) (argOf (k := 1) (t := .var ⟨"MacAdd",.fresh⟩) rfl ρ))
  exact congrArg some this

include adm valid in
/-- An initiator's own address is never a responder's own address: the two devices draw them. -/
theorem macsDiffer {j : Nat} {π : GSubst FV PV} (f127 : Fired ex j R[127] π) {k : Nat} {τ : GSubst FV PV}
    (ρ : Fired ex k R[128] τ) : cls (v π "MacAddI") ≠ cls (v τ "MacAddR") := by
  intro same
  obtain ⟨_,ρ4,f4⟩ := initAnchor valid f127 R[127].premises[1] (List.getElem_mem ..) (by decide)
  obtain ⟨_,π14,f14⟩ := respAnchor valid ρ R[128].premises[1] (List.getElem_mem ..) (by decide)
  obtain ⟨_,ρ5,f5,_⟩ := resDevice valid f14 R[14].premises[1] (List.getElem_mem ..) rfl rfl
  have i1 := initCol1 adm valid f4 f127 R[127].premises[1] (List.getElem_mem ..) (by decide)
  have r5 := respCol5 adm valid f5 f14 ρ R[128].premises[1] (List.getElem_mem ..) (by decide)
  rw [argOf (t := mv "MacAddI") rfl π] at i1
  rw [argOf (t := mv "MacAddR") rfl τ] at r5
  have eq : cls (fr ρ4 "MacAdd") = cls (fr ρ5 "MacAdd") :=
    (Option.some.inj i1).symm.trans (same.trans (Option.some.inj r5))
  have a : (⟨"Fr",false,[cls (fr ρ4 "MacAdd")]⟩ : GFact FV PV E) ∈ (R[4].inst E ρ4).premises :=
    List.mem_map_of_mem (List.getElem_mem (l := R[4].premises) (n := 0) (by decide))
  have b : (⟨"Fr",false,[cls (fr ρ5 "MacAdd")]⟩ : GFact FV PV E) ∈ (R[5].inst E ρ5).premises :=
    List.mem_map_of_mem (List.getElem_mem (l := R[5].premises) (n := 0) (by decide))
  obtain rfl := f4.sameAllocationTime f5 valid clean eq a b
  exact apart f4 f5 (by decide)

include adm valid in
/-- Two `FSecAuthLTK` actions for one key in both directions, with `A5` and `A6`, give an
initiator's check and a responder's final step with that key. -/
theorem matched {I Rr L : M} {ti tj : Rat}
    (fi : ex.trace.actionOccursAt (row "FSecAuthLTK" [cls I,cls Rr,cls L]) ti)
    (fj : ex.trace.actionOccursAt (row "FSecAuthLTK" [cls Rr,cls I,cls L]) tj)
    (a5 : ∀ t, ex.trace.actionOccursAt (row "Commit_Init" [cls I,cls Rr,cls (pair (lit "LTK") L)]) t →
      ∃ j, ex.trace.actionOccursAt (row "Running_Res" [cls Rr,cls I,cls (pair (lit "LTK") L)]) j)
    (a6 : ∀ t, ex.trace.actionOccursAt (row "Commit_Res" [cls Rr,cls I,cls (pair (lit "LTK") L)]) t →
      ∃ j, ex.trace.actionOccursAt (row "Running_Init" [cls I,cls Rr,cls (pair (lit "LTK") L)]) j) :
    ∃ k σ k' τ, Fired ex k R[129] σ ∧ Fired ex k' R[128] τ ∧ cls (v σ "LTKI") = cls L ∧
      cls (ltkRT.inst τ) = cls L := by
  obtain ⟨ep,he,σ,k,fire,rfl,same⟩ := Execution.fired_of_action valid fi
  change ep ∈ [(R[128],R[128].actions[8]),(R[129],R[129].actions[6])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · obtain ⟨ep',he',σ',k',fire',rfl,same'⟩ := Execution.fired_of_action valid fj
    change ep' ∈ [(R[128],R[128].actions[8]),(R[129],R[129].actions[6])] at he'
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he'
    rcases he' with rfl | rfl
    · have commit := (fire'.firingAt valid).action R[128].actions[3] (List.getElem_mem ..)
      change ex.trace.actionOccursAt (row "Commit_Res" [cls (v σ' "MacAddR"),cls (v σ' "MacAddI"),
        cls (pair (lit "LTK") (ltkRT.inst σ'))]) _ at commit
      have c0 : cls (v σ' "MacAddR") = cls Rr := Option.some.inj (col same' 0)
      have c1 : cls (v σ' "MacAddI") = cls I := Option.some.inj (col same' 1)
      have c2 : cls (ltkRT.inst σ') = cls L := Option.some.inj (col same' 2)
      rw [c0,c1,show cls (pair (lit "LTK") (ltkRT.inst σ')) = cls (pair (lit "LTK") L) from pairCongr rfl c2] at commit
      obtain ⟨_,run⟩ := a6 _ commit
      obtain ⟨ep'',he'',π,_,f127,rfl,same''⟩ := Execution.fired_of_action valid run
      change ep'' ∈ [(R[20],R[20].actions[0]),(R[127],R[127].actions[0])] at he''
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he''
      rcases he'' with rfl | rfl
      · exact absurd (litInj _ _ (parts (Option.some.inj (col same'' 2))).1) (by decide)
      · have mI : cls (v π "MacAddI") = cls I := Option.some.inj (col same'' 0)
        have mR : cls (v σ "MacAddR") = cls I := Option.some.inj (col same 0)
        exact (macsDiffer adm valid f127 fire (mI.trans mR.symm)).elim
    · exact ⟨k',σ',k,σ,fire',fire,Option.some.inj (col same' 2),Option.some.inj (col same 2)⟩
  · have commit := (fire.firingAt valid).action R[129].actions[1] (List.getElem_mem ..)
    change ex.trace.actionOccursAt (row "Commit_Init" [cls (v σ "MacAddI"),cls (v σ "MacAddR"),
      cls (pair (lit "LTK") (v σ "LTKI"))]) _ at commit
    have lσ : cls (v σ "LTKI") = cls L := Option.some.inj (col same 2)
    have c0 : cls (v σ "MacAddI") = cls I := Option.some.inj (col same 0)
    have c1 : cls (v σ "MacAddR") = cls Rr := Option.some.inj (col same 1)
    rw [c0,c1,show cls (pair (lit "LTK") (v σ "LTKI")) = cls (pair (lit "LTK") L) from pairCongr rfl lσ] at commit
    obtain ⟨_,run⟩ := a5 _ commit
    obtain ⟨ep',he',τ,k',ρ,rfl,same'⟩ := Execution.fired_of_action valid run
    change ep' ∈ [(R[19],R[19].actions[0]),(R[128],R[128].actions[0])] at he'
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he'
    rcases he' with rfl | rfl
    · exact absurd (litInj _ _ (parts (Option.some.inj (col same' 2))).1) (by decide)
    · exact ⟨k,σ,k',τ,fire,ρ,lσ,(parts (Option.some.inj (col same' 2))).2⟩

include adm valid in
/-- The initiator checks after Just Works or after numeric comparison. -/
theorem initPath {k : Nat} {σ : GSubst FV PV} (θ : Fired ex k R[129] σ) :
    ∃ j π, Fired ex j R[127] π ∧ R[127].conclusions[1].inst E π = R[129].premises[0].inst E σ ∧
    ((∃ j' π', Fired ex j' R[64] π' ∧ R[64].conclusions[0].inst E π' = R[127].premises[1].inst E π) ∨
     (∃ j' π', Fired ex j' R[50] π' ∧ R[50].conclusions[0].inst E π' = R[127].premises[1].inst E π)) := by
  obtain ⟨d,hd,π,j,_,f127,e1⟩ := θ.origin valid R[129].premises[0] (List.getElem_mem ..)
  change d ∈ [(R[127],R[127].conclusions[1])] at hd
  obtain rfl := List.mem_singleton.mp hd
  refine ⟨j,π,f127,e1,?_⟩
  obtain ⟨d,hd,π2,j2,_,g,e2⟩ := f127.origin valid R[127].premises[1] (List.getElem_mem ..)
  change d ∈ [(R[50],R[50].conclusions[0]),(R[64],R[64].conclusions[0]),(R[92],R[92].conclusions[1]),
    (R[93],R[93].conclusions[1]),(R[94],R[94].conclusions[1]),(R[95],R[95].conclusions[1]),
    (R[108],R[108].conclusions[0]),(R[110],R[110].conclusions[0]),(R[126],R[126].conclusions[0])] at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inr ⟨j2,π2,g,e2⟩
  · exact .inl ⟨j2,π2,g,e2⟩
  · exact (Network.neverFires valid g (by decide)).elim
  · exact (Network.neverFires valid g (by decide)).elim
  · exact (initPEd adm valid θ e1 g e2).elim
  · exact (Network.neverFires valid g (by decide)).elim
  · exact (initPEi adm valid g).elim
  · exact (Network.neverFires valid g (by decide)).elim
  · exact (Columns.neverFires valid g (by decide)).elim

end

end BLE_SC_JW_NC_PE_OOB.Keys
