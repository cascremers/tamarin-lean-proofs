import External.ble_sc_pairing.BLE_SC_KeyboardDisplay_KeyboardDisplay.UserStep

/-! Agreement on the long-term key. Without Just Works, the initiator commits after numeric
comparison, and the user compared its second value with the responder's second value. Equal
values give equal Diffie-Hellman shares, nonces, requests and responses, so the two devices
derive the same long-term key. -/

namespace BLE_SC_JW_NC_PE_OOB.Agreement
open Tamarin.Semantics Basics Runs Channel Confirm Sources Flow Modes UserStep

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

abbrev fv (s : String) : TheoryTerm := .var ⟨s,.fresh⟩

abbrev respT17 : TheoryTerm := .app "pair" [mv "MacAddR",.app "pair" [mv "MacAddI",.app "pair" [.pub "response",
  .app "pair" [mv "IOCapabilityR",.app "pair" [mv "OOBflagR",.app "pair" [mv "MITMR",mv "KeySizeRes"]]]]]]
abbrev respT14 : TheoryTerm := .app "pair" [mv "MacAddR",.app "pair" [mv "MacAddI",.app "pair" [.pub "response",
  .app "pair" [mv "IOCapabilityR",.app "pair" [.pub "0",.app "pair" [mv "MITMR",.pub "16"]]]]]]
abbrev reqT13 : TheoryTerm := .app "pair" [mv "MacAddI",.app "pair" [mv "MacAddR",.app "pair" [mv "InitD",
  .app "pair" [.pub "Req",.app "pair" [mv "IOCapabilityI",.app "pair" [.pub "0",.app "pair" [mv "MITMI",.pub "16"]]]]]]]
abbrev reqT14 : TheoryTerm := .app "pair" [mv "MacAddI",.app "pair" [mv "MacAddR",.app "pair" [mv "InitD",
  .app "pair" [.pub "Req",.app "pair" [mv "IOCapabilityI",.app "pair" [mv "OOBflagI",
  .app "pair" [mv "MITMI",mv "KeySizeInit"]]]]]]]
abbrev ltkIT : TheoryTerm :=
  .app "resize" [.app "snd" [.app "f5" [mv "DHKeyI",fv "Na",mv "Nb",mv "MacAddI",mv "MacAddR"]],mv "KeySizeRes"]
abbrev ltkRT : TheoryTerm :=
  .app "resize" [.app "snd" [.app "f5" [mv "DHKeyR",mv "Na",fv "Nb",mv "MacAddI",mv "MacAddR"]],mv "KeySizeInit"]

theorem app1 (f : FunctionSymbolName) {a b : M} (h : cls a = cls b) : cls (.app f [a]) = cls (.app f [b]) :=
  appCongr f (by simp only [List.map_cons,List.map_nil,h])

theorem app2 (f : FunctionSymbolName) {a b c d : M} (h1 : cls a = cls c) (h2 : cls b = cls d) :
    cls (.app f [a,b]) = cls (.app f [c,d]) :=
  appCongr f (by simp only [List.map_cons,List.map_nil,h1,h2])

theorem app5 (f : FunctionSymbolName) {a b c d e a' b' c' d' e' : M} (h1 : cls a = cls a') (h2 : cls b = cls b')
    (h3 : cls c = cls c') (h4 : cls d = cls d') (h5 : cls e = cls e') :
    cls (.app f [a,b,c,d,e]) = cls (.app f [a',b',c',d',e']) :=
  appCongr f (by simp only [List.map_cons,List.map_nil,h1,h2,h3,h4,h5])

theorem g2Parts {A B C D A' B' C' D' : TheoryTerm} {τ σ : GSubst FV PV} (sτ : τ.RespectsSorts T.sig)
    (sσ : σ.RespectsSorts T.sig) (dA : A.declared T.sig = true) (dB : B.declared T.sig = true)
    (dC : C.declared T.sig = true) (dD : D.declared T.sig = true) (dA' : A'.declared T.sig = true)
    (dB' : B'.declared T.sig = true) (dC' : C'.declared T.sig = true) (dD' : D'.declared T.sig = true)
    (h : cls ((Term.app "g2" [A,B,C,D]).inst τ) = cls ((Term.app "g2" [A',B',C',D']).inst σ)) :
    cls (A.inst τ) = cls (A'.inst σ) ∧ cls (B.inst τ) = cls (B'.inst σ) ∧ cls (C.inst τ) = cls (C'.inst σ) ∧
      cls (D.inst τ) = cls (D'.inst σ) := by
  rw [Term.inst_app,Term.inst_app] at h
  have s4 : T.sig.hasSym "g2" 4 = true := by decide
  exact ⟨freeArg (by decide) s4 s4 h 0 rfl rfl (built τ sτ A dA) (built σ sσ A' dA'),
    freeArg (by decide) s4 s4 h 1 rfl rfl (built τ sτ B dB) (built σ sσ B' dB'),
    freeArg (by decide) s4 s4 h 2 rfl rfl (built τ sτ C dC) (built σ sσ C' dC'),
    freeArg (by decide) s4 s4 h 3 rfl rfl (built τ sτ D dD) (built σ sσ D' dD')⟩

/-- The key column of a state is the power of its peer's share by its own secret. -/
theorem keyOf {names : List String} {g : GFact FV PV E} (h : KeyHolds names g) (hn : names.contains g.name = true)
    {a b c : Q} (h9 : g.args[9]? = some a) (h10 : g.args[10]? = some b) (h11 : g.args[11]? = some c) :
    ∃ s pk : M, a = cls s ∧ b = cls pk ∧ c = cls (.app "exp" [pk,s]) := by
  obtain ⟨s,pk,e9,e10,e11⟩ := h hn
  exact ⟨s,pk,Option.some.inj (h9.symm.trans e9),Option.some.inj (h10.symm.trans e10),
    Option.some.inj (h11.symm.trans e11)⟩

section
variable {ex : Exe} (adm : T.IsAdmissibleTrace ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include adm valid in
/-- Without Just Works, the long-term key of the initiator's commitment is the long-term key of
the responder's commitment, when the two name the same devices. -/
theorem core (noIJW : ∀ t, ¬ ex.trace.actionOccursAt (row "InitDJW" []) t)
    (noRJW : ∀ t, ¬ ex.trace.actionOccursAt (row "ResDJW" []) t)
    {k : Nat} {σ : GSubst FV PV} (θ : Fired ex k R[129] σ) {k' : Nat} {τ : GSubst FV PV} (ρ : Fired ex k' R[128] τ)
    (macI : cls ((mv "MacAddI").inst σ) = cls ((mv "MacAddI").inst τ))
    (macR : cls ((mv "MacAddR").inst σ) = cls ((mv "MacAddR").inst τ)) :
    cls ((mv "LTKI").inst σ) = cls (ltkRT.inst τ) := by
  obtain ⟨_,π1,_,f127,e1,_,π2,_,f64,e2⟩ := initFinish adm valid noIJW θ
  obtain ⟨d,hd,π3,_,_,f62,e3⟩ := f64.origin valid R[64].premises[0] (List.getElem_mem ..)
  change d ∈ [(R[62],R[62].conclusions[1])] at hd
  obtain rfl := List.mem_singleton.mp hd
  obtain ⟨_,ρ4,f4⟩ := initAnchor valid θ R[129].premises[0] (List.getElem_mem ..) (by decide)
  obtain ⟨_,ρ14,f14⟩ := respAnchor valid ρ R[128].premises[1] (List.getElem_mem ..) (by decide)
  rcases userStep adm valid f4 f62 f64 with ⟨_,τ61,g61,hR⟩ | ⟨_,κ,rB,pB,hpB,gB,pBn,pBc⟩
  rotate_left
  · exfalso
    have cB := respC2 adm valid f14 gB pB hpB pBn pBc
    rcases resFinish adm valid noRJW ρ with ⟨_,π63,_,g63,_⟩ | ⟨_,π103,g103⟩
    · have c := respC2 adm valid f14 g63 R[63].premises[0] (List.getElem_mem ..) (by decide)
        (t := mv "IOCapabilityI") rfl
      have nc := Columns.value valid g63 R[63].premises[0] (List.getElem_mem ..)
        (e := ("NC_State_Res_ReDisplayed",2,Columns.nc)) (by decide) rfl (t := mv "IOCapabilityI") rfl
      exact notNC nc (c.trans cB.symm) (by decide) (by decide)
    · have c := respC2 adm valid f14 g103 R[103].premises[0] (List.getElem_mem ..) (by decide)
        (t := .pub "KeyboardOnly") rfl
      exact absurd (litInj _ _ (c.trans cB.symm)) (by decide)
  rcases resFinish adm valid noRJW ρ with ⟨_,π63,_,g63,e63⟩ | ⟨_,π103,g103⟩
  rotate_left
  · exfalso
    have c := respC2 adm valid f14 g103 R[103].premises[0] (List.getElem_mem ..) (by decide)
      (t := .pub "KeyboardOnly") rfl
    have c' := respC2 adm valid f14 g61 R[61].premises[0] (List.getElem_mem ..) (by decide)
      (t := mv "IOCapabilityI") rfl
    have nc := Columns.value valid g61 R[61].premises[0] (List.getElem_mem ..)
      (e := ("NC_State_Res_Displayed",2,Columns.nc)) (by decide) rfl (t := mv "IOCapabilityI") rfl
    exact notNC nc (c'.trans c.symm) (by decide) (by decide)
  -- The responder's run: the display that the user compared is the one before its commitment.
  obtain ⟨d,hd,τ61',_,_,g61',e61⟩ := g63.origin valid R[63].premises[0] (List.getElem_mem ..)
  change d ∈ [(R[61],R[61].conclusions[1])] at hd
  obtain rfl := List.mem_singleton.mp hd
  obtain rfl := respCut adm valid 3 (by decide) g61' g61 (by decide) (by decide)
  have s61 := sameConclusionAt g61' g61 1 (by decide) (by decide)
  -- Columns of the responder's state at its commitment.
  have rCol (x : TheoryTerm) (n : Nat) (h61 : R[61].conclusions[1].args[n]? = some x)
      (h63 : R[63].premises[0].args[n]? = some x) (h63' : R[63].conclusions[0].args[n]? = some x)
      (h128 : R[128].premises[1].args[n]? = some x) : cls (x.inst τ61) = cls (x.inst τ) :=
    (link s61 n h61 h61).symm.trans ((link e61 n h61 h63).trans (link e63 n h63' h128))
  -- Columns of the initiator's state at its commitment.
  have iCol (x : TheoryTerm) (n : Nat) (h62 : R[62].conclusions[1].args[n]? = some x)
      (h64 : R[64].premises[0].args[n]? = some x) (h64' : R[64].conclusions[0].args[n]? = some x)
      (h127 : R[127].premises[1].args[n]? = some x) : cls (x.inst π3) = cls (x.inst π1) :=
    (link e3 n h62 h64).trans (link e2 n h64' h127)
  -- The compared values.
  have hx := hArg g61.sorted f62.sorted (by decide) (by decide) hR
  obtain ⟨hg,hrr⟩ := pairParts hx
  obtain ⟨pkI,pkR,na,nb⟩ := g2Parts (A := mv "DHpkI") (B := .app "exp" [.pub "g",fv "skR"]) (C := mv "Na")
    (D := fv "Nb") (A' := .app "exp" [.pub "g",fv "skI"]) (B' := mv "DHpkR") (C' := fv "Na") (D' := mv "Nb")
    g61.sorted f62.sorted (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) hg
  obtain ⟨req,resp⟩ := pairParts hrr
  -- The key sizes.
  have ksR : cls ((mv "KeySizeRes").inst π1) = cls (lit "16") := by
    obtain ⟨d,hd,κa,_,_,g17a,ea⟩ := f127.origin valid R[127].premises[0] (List.getElem_mem ..)
    change d ∈ [(R[17],R[17].conclusions[1])] at hd
    obtain rfl := List.mem_singleton.mp hd
    obtain ⟨d,hd,κb,_,_,g17b,eb⟩ := f62.origin valid R[62].premises[2] (List.getElem_mem ..)
    change d ∈ [(R[17],R[17].conclusions[2])] at hd
    obtain rfl := List.mem_singleton.mp hd
    obtain rfl := initCut adm valid 1 (by decide) g17a g17b (by decide) (by decide)
    have same := sameConclusionAt g17a g17b 1 (by decide) (by decide)
    obtain ⟨d,hd,la,_,_,g14a,ed⟩ := g61.origin valid R[61].premises[2] (List.getElem_mem ..)
    change d ∈ [(R[14],R[14].conclusions[4]),(R[16],R[16].conclusions[4])] at hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl | rfl
    · have r1 := link eb 1 (s := respT17) (t := mv "response") rfl rfl
      have r2 := link ed 1 (s := respT14) (t := mv "response") rfl rfl
      have all := r1.trans (resp.symm.trans r2.symm)
      have last := (pairParts (pairParts (pairParts (pairParts (pairParts (pairParts all).2).2).2).2).2).2
      exact (link ea 0 (s := mv "KeySizeRes") (t := mv "KeySizeRes") rfl rfl).symm.trans
        ((link same 0 (s := mv "KeySizeRes") (t := mv "KeySizeRes") rfl rfl).trans last)
    · exact (Columns.neverFires valid g14a (by decide)).elim
  have ksI : cls ((mv "KeySizeInit").inst τ) = cls (lit "16") := by
    obtain ⟨d,hd,lb,_,_,g14b,eb⟩ := ρ.origin valid R[128].premises[0] (List.getElem_mem ..)
    change d ∈ [(R[14],R[14].conclusions[3]),(R[16],R[16].conclusions[3])] at hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl | rfl
    rotate_left
    · exact (Columns.neverFires valid g14b (by decide)).elim
    obtain ⟨d,hd,la,_,_,g14a,ed⟩ := g61.origin valid R[61].premises[2] (List.getElem_mem ..)
    change d ∈ [(R[14],R[14].conclusions[4]),(R[16],R[16].conclusions[4])] at hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl | rfl
    rotate_left
    · exact (Columns.neverFires valid g14a (by decide)).elim
    obtain rfl := responseOnce adm valid g14a g14b
    have same := sameConclusionAt g14a g14b 3 (by decide) (by decide)
    obtain ⟨d,hd,κb,_,_,g17b,ec⟩ := f62.origin valid R[62].premises[2] (List.getElem_mem ..)
    change d ∈ [(R[17],R[17].conclusions[2])] at hd
    obtain rfl := List.mem_singleton.mp hd
    obtain ⟨d,hd,κc,_,_,g13,ef⟩ := g17b.origin valid R[17].premises[2] (List.getElem_mem ..)
    change d ∈ [(R[13],R[13].conclusions[3]),(R[15],R[15].conclusions[3])] at hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl | rfl
    rotate_left
    · exact (Columns.neverFires valid g13 (by decide)).elim
    have q1 := link ed 0 (s := reqT14) (t := mv "request") rfl rfl
    have q2 := link ec 0 (s := mv "request") (t := mv "request") rfl rfl
    have q3 := link ef 0 (s := reqT13) (t := mv "request") rfl rfl
    have all := q1.trans (req.trans (q2.symm.trans q3.symm))
    have last := (pairParts (pairParts (pairParts (pairParts (pairParts (pairParts (pairParts all).2).2).2).2).2).2).2
    exact (link eb 0 (s := mv "KeySizeInit") (t := mv "KeySizeInit") rfl rfl).symm.trans
      ((link same 0 (s := mv "KeySizeInit") (t := mv "KeySizeInit") rfl rfl).symm.trans last)
  -- The Diffie-Hellman keys.
  obtain ⟨sI,pI,hsI,hpI,hkI⟩ := keyOf (initKey valid f127 R[127].premises[1] (List.getElem_mem ..))
    (by show initKeyed.contains R[127].premises[1].name = true; decide)
    (argOf (t := fv "skI") rfl π1) (argOf (t := mv "DHpkR") rfl π1) (argOf (t := mv "DHKeyI") rfl π1)
  obtain ⟨sR,pR,hsR,hpR,hkR⟩ := keyOf (respKey valid ρ R[128].premises[1] (List.getElem_mem ..))
    (by show respKeyed.contains R[128].premises[1].name = true; decide)
    (argOf (t := fv "skR") rfl τ) (argOf (t := mv "DHpkI") rfl τ) (argOf (t := mv "DHKeyR") rfl τ)
  have skI := iCol (fv "skI") 9 rfl rfl rfl rfl
  have skR := rCol (fv "skR") 9 rfl rfl rfl rfl
  have dhpkR := iCol (mv "DHpkR") 10 rfl rfl rfl rfl
  have dhpkI := rCol (mv "DHpkI") 10 rfl rfl rfl rfl
  have keyI : cls ((mv "DHKeyI").inst π1) =
      cls (.app "exp" [.app "exp" [lit "g",(fv "skR").inst τ61],(fv "skI").inst π3]) :=
    hkI.trans (app2 "exp" (hpI.symm.trans (dhpkR.symm.trans pkR.symm)) (hsI.symm.trans skI.symm))
  have keyR : cls ((mv "DHKeyR").inst τ) =
      cls (.app "exp" [.app "exp" [lit "g",(fv "skI").inst π3],(fv "skR").inst τ61]) :=
    hkR.trans (app2 "exp" (hpR.symm.trans (dhpkI.symm.trans pkI)) (hsR.symm.trans skR.symm))
  have key := keyI.trans ((powersCommute (lit "g") _ _).trans keyR.symm)
  -- The long-term keys.
  have ltkI := link e1 17 (s := ltkIT) (t := mv "LTKI") rfl rfl
  have nonceA : cls ((fv "Na").inst π1) = cls ((mv "Na").inst τ) :=
    (iCol (fv "Na") 14 rfl rfl rfl rfl).symm.trans (na.symm.trans (rCol (mv "Na") 14 rfl rfl rfl rfl))
  have nonceB : cls ((mv "Nb").inst π1) = cls ((fv "Nb").inst τ) :=
    (iCol (mv "Nb") 15 rfl rfl rfl rfl).symm.trans (nb.symm.trans (rCol (fv "Nb") 15 rfl rfl rfl rfl))
  have mI := (link e1 1 (s := mv "MacAddI") (t := mv "MacAddI") rfl rfl).trans macI
  have mR := (link e1 5 (s := mv "MacAddR") (t := mv "MacAddR") rfl rfl).trans macR
  refine ltkI.symm.trans ?_
  exact app2 "resize" (app1 "snd" (app5 "f5" key nonceA nonceB mI mR)) (ksR.trans ksI.symm)

include adm valid in
/-- The two devices cannot both fail to agree on the long-term key: if the responder's
agreement (A4) fails, then the initiator's agreement (A3) holds. -/
theorem notBoth {a b LTKI LTKR : M}
    (nA3 : ¬ ∀ t, ex.trace.actionOccursAt (row "Commit_Init" [cls a,cls b,cls (pair (lit "LTK") LTKI)]) t →
      (∃ j, ex.trace.actionOccursAt (row "Running_Res" [cls b,cls a,cls (pair (lit "LTK") LTKI)]) j) ∨
      ∃ k, ex.trace.actionOccursAt (row "InitDJW" []) k)
    (nA4 : ¬ ∀ t, ex.trace.actionOccursAt (row "Commit_Res" [cls b,cls a,cls (pair (lit "LTK") LTKR)]) t →
      (∃ j, ex.trace.actionOccursAt (row "Running_Init" [cls a,cls b,cls (pair (lit "LTK") LTKR)]) j) ∨
      ∃ k, ex.trace.actionOccursAt (row "ResDJW" []) k) : False := by
  apply nA4
  intro t c
  by_cases hR : ∃ k, ex.trace.actionOccursAt (row "ResDJW" []) k
  · exact .inr hR
  have noRJW : ∀ k, ¬ ex.trace.actionOccursAt (row "ResDJW" []) k := fun k hk => hR ⟨k,hk⟩
  exfalso
  obtain ⟨ep,he,τ,k',ρ,rfl,same⟩ := Execution.fired_of_action valid c
  change ep ∈ [(R[128],R[128].actions[3]),(R[128],R[128].actions[4])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  rotate_left
  · exact absurd (litInj _ _ (parts (Option.some.inj (col same 2))).1) (by decide)
  have rR : cls (v τ "MacAddR") = cls b := Option.some.inj (col same 0)
  have rI : cls (v τ "MacAddI") = cls a := Option.some.inj (col same 1)
  apply nA3
  intro t' c'
  by_cases hI : ∃ k, ex.trace.actionOccursAt (row "InitDJW" []) k
  · exact .inr hI
  have noIJW : ∀ k, ¬ ex.trace.actionOccursAt (row "InitDJW" []) k := fun k hk => hI ⟨k,hk⟩
  obtain ⟨ep,he,σ,k,fire,rfl,same'⟩ := Execution.fired_of_action valid c'
  change ep ∈ [(R[129],R[129].actions[1]),(R[129],R[129].actions[2])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  rotate_left
  · exact absurd (litInj _ _ (parts (Option.some.inj (col same' 2))).1) (by decide)
  have iI : cls (v σ "MacAddI") = cls a := Option.some.inj (col same' 0)
  have iR : cls (v σ "MacAddR") = cls b := Option.some.inj (col same' 1)
  have iK : cls (v σ "LTKI") = cls LTKI := (parts (Option.some.inj (col same' 2))).2
  have key := core adm valid noIJW noRJW fire ρ (iI.trans rI.symm) (iR.trans rR.symm)
  -- The responder's step that committed also announced its run with the same key.
  have run := (ρ.firingAt valid).action R[128].actions[0] (List.getElem_mem ..)
  change ex.trace.actionOccursAt (row "Running_Res" [cls (v τ "MacAddR"),cls (v τ "MacAddI"),
    cls (pair (lit "LTK") (ltkRT.inst τ))]) _ at run
  rw [rR,rI,show cls (pair (lit "LTK") (ltkRT.inst τ)) = cls (pair (lit "LTK") LTKI) from
    pairCongr rfl (key.symm.trans iK)] at run
  exact .inl ⟨_,run⟩

end

end BLE_SC_JW_NC_PE_OOB.Agreement
