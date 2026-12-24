import External.ble_sc_pairing.BLE_SC_KeyboardDisplay_KeyboardDisplay.Keys

/-! `SecAuthLTK`: when both devices state `FSecAuthLTK` for one long-term key and both agree on
it (`A5` and `A6`), the network never learns the key. The two statements, with `A5`, or with `A6`
and the devices' distinct addresses, give an initiator's check and a responder's final step with
the key. After numeric comparison, the user compared the two devices' shares, so the key comes
from the power of a device's share by the other device's secret. After Just Works, the
responder's nonce stayed hidden until the initiator drew its own, so the commitment that the
initiator checked names a device's share; then only the network could have made the MAC that
the initiator expects, which names `'NoInputNoOutput'`, and the network cannot make it. -/

namespace BLE_SC_JW_NC_PE_OOB.SecAuthLTK
open Tamarin.Semantics Basics Runs Flow Confirm Modes Secrecy Agreement Keys UserStep Hidden Reveal
open scoped Classical

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

section
variable {ex : Exe} {nm am : FV → Bool}

/-- The power of the generator by two device secrets is marked. -/
theorem markedKey {s1 s2 : M} (h1 : Sk (view ex nm am (cls s1))) (h2 : Sk (view ex nm am (cls s2))) :
    (view ex nm am (cls (.app "exp" [.app "exp" [lit "g",s1],s2])) []).obs 0 = true := by
  rw [viewExp,powerSk h2,viewExp,powerSk h1]
  rfl

/-- A long-term key of size 16 is marked when its Diffie-Hellman key is. -/
theorem ltkMarked (K a b c d ks : M) (hks : cls ks = cls (lit "16")) :
    (view ex nm am (cls (.app "resize" [.app "snd" [.app "f5" [K,a,b,c,d]],ks])) []).obs 0 =
      (view ex nm am (cls K) []).obs 0 := by
  rw [viewResize,hks,notSeven "16" (by decide)]
  simp only [Bool.false_eq_true,↓reduceIte]
  rw [viewSnd,viewF5]
  rfl

end

section
variable {ex : Exe} (adm : T.IsAdmissibleTrace ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include adm valid in
/-- After numeric comparison, the initiator's long-term key comes from the power of the
responder's share by the initiator's secret, so the network never learns it. -/
theorem ncSecret {k : Nat} {σ : GSubst FV PV} (θ : Fired ex k R[129] σ) {j : Nat} {π1 : GSubst FV PV}
    (f127 : Fired ex j R[127] π1) (e1 : R[127].conclusions[1].inst E π1 = R[129].premises[0].inst E σ)
    {j' : Nat} {π2 : GSubst FV PV} (f64 : Fired ex j' R[64] π2)
    (e2 : R[64].conclusions[0].inst E π2 = R[127].premises[1].inst E π1)
    (notDO : ¬ DisplayOnlyPeer ex) {t : Rat} (kn : ex.trace.actionOccursAt (row "K" [cls (v σ "LTKI")]) t) : False := by
  obtain ⟨d,hd,π3,_,_,f62,e3⟩ := f64.origin valid R[64].premises[0] (List.getElem_mem ..)
  change d ∈ [(R[62],R[62].conclusions[1])] at hd
  obtain rfl := List.mem_singleton.mp hd
  obtain ⟨_,ρ4,f4⟩ := initAnchor valid θ R[129].premises[0] (List.getElem_mem ..) (by decide)
  rcases userStep adm valid f4 f62 f64 with ⟨_,τ61,g61,hR⟩ | dop
  rotate_left
  · exact notDO dop
  have iCol (x : TheoryTerm) (n : Nat) (h62 : R[62].conclusions[1].args[n]? = some x)
      (h64 : R[64].premises[0].args[n]? = some x) (h64' : R[64].conclusions[0].args[n]? = some x)
      (h127 : R[127].premises[1].args[n]? = some x) : cls (x.inst π3) = cls (x.inst π1) :=
    (link e3 n h62 h64).trans (link e2 n h64' h127)
  have hx := hArg g61.sorted f62.sorted (by decide) (by decide) hR
  obtain ⟨hg,hrr⟩ := pairParts hx
  obtain ⟨_,pkR,_,_⟩ := g2Parts (A := mv "DHpkI") (B := .app "exp" [.pub "g",fv "skR"]) (C := mv "Na")
    (D := fv "Nb") (A' := .app "exp" [.pub "g",fv "skI"]) (B' := mv "DHpkR") (C' := fv "Na") (D' := mv "Nb")
    g61.sorted f62.sorted (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) hg
  obtain ⟨_,resp⟩ := pairParts hrr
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
  obtain ⟨sI,pI,hsI,hpI,hkI⟩ := keyOf (initKey valid f127 R[127].premises[1] (List.getElem_mem ..))
    (by show initKeyed.contains R[127].premises[1].name = true; decide)
    (argOf (t := fv "skI") rfl π1) (argOf (t := mv "DHpkR") rfl π1) (argOf (t := mv "DHKeyI") rfl π1)
  have dhpkR := iCol (mv "DHpkR") 10 rfl rfl rfl rfl
  have keyI : cls (v π1 "DHKeyI") = cls (.app "exp" [.app "exp" [lit "g",fr τ61 "skR"],sI]) :=
    hkI.trans (app2 "exp" (hpI.symm.trans (dhpkR.symm.trans pkR.symm)) rfl)
  let nm : FV → Bool := fun _ => false
  have skR : Sk (view ex nm nm (cls (fr τ61 "skR"))) :=
    (premiseF valid nm nm g61 R[61].premises[0] (List.getElem_mem ..)).2.2 _
      (selectAt (cols := skCols) (by decide) (List.mem_singleton_self 9) (t := fv "skR") rfl τ61)
  have skI : Sk (view ex nm nm (cls sI)) := by
    have := (premiseF valid nm nm f127 R[127].premises[1] (List.getElem_mem ..)).2.2 _
      (selectAt (cols := skCols) (by decide) (List.mem_singleton_self 9) (t := fv "skI") rfl π1)
    rw [hsI] at this
    exact this
  have ltkI := link e1 17 (s := ltkIT) (t := mv "LTKI") rfl rfl
  have pub := (known valid nm nm kn) []
  change goodF (view ex nm nm (cls (v σ "LTKI")) []) at pub
  rw [show cls (v σ "LTKI") = cls (ltkIT.inst π1) from ltkI.symm] at pub
  change goodF (view ex nm nm (cls (.app "resize" [.app "snd" [.app "f5" [v π1 "DHKeyI",fr π1 "Na",v π1 "Nb",
    v π1 "MacAddI",v π1 "MacAddR"]],v π1 "KeySizeRes"])) []) at pub
  have marked := ltkMarked (ex := ex) (nm := nm) (am := nm) (v π1 "DHKeyI") (fr π1 "Na") (v π1 "Nb")
    (v π1 "MacAddI") (v π1 "MacAddR") (v π1 "KeySizeRes") ksR
  have obs := pub.2
  rw [marked,keyI,markedKey skR skI] at obs
  exact Bool.noConfusion obs

include adm valid in
/-- After Just Works with a responder whose long-term key matches, the initiator's check never
passes. The responder's nonce stays hidden until the initiator draws its own nonce, so the
commitment that the initiator received names a device's share and its MAC key is secret; the MAC
that the initiator expects names `'NoInputNoOutput'`, so only the network could have made it. -/
theorem jwSecret {k : Nat} {σ : GSubst FV PV} (θ : Fired ex k R[129] σ) {j : Nat} {π1 : GSubst FV PV}
    (f127 : Fired ex j R[127] π1) (e1 : R[127].conclusions[1].inst E π1 = R[129].premises[0].inst E σ)
    {j2 : Nat} {π2 : GSubst FV PV} (f50 : Fired ex j2 R[50] π2)
    (e2 : R[50].conclusions[0].inst E π2 = R[127].premises[1].inst E π1)
    {k' : Nat} {τ : GSubst FV PV} (ρ : Fired ex k' R[128] τ) (ltk : cls (v σ "LTKI") = cls (ltkRT.inst τ)) :
    False := by
  obtain ⟨d,hd,π3,_,_,g48,e3⟩ := f50.origin valid R[50].premises[0] (List.getElem_mem ..)
  change d ∈ [(R[48],R[48].conclusions[0])] at hd
  obtain rfl := List.mem_singleton.mp hd
  obtain ⟨d,hd,π4,i4,_,g45,e4⟩ := g48.origin valid R[48].premises[0] (List.getElem_mem ..)
  change d ∈ [(R[22],R[22].conclusions[1]),(R[35],R[35].conclusions[1]),(R[36],R[36].conclusions[1]),(R[37],R[37].conclusions[1]),(R[38],R[38].conclusions[1]),(R[39],R[39].conclusions[1]),(R[40],R[40].conclusions[1]),(R[41],R[41].conclusions[1]),(R[42],R[42].conclusions[1]),(R[43],R[43].conclusions[1]),(R[44],R[44].conclusions[1]),(R[45],R[45].conclusions[1]),(R[46],R[46].conclusions[1])] at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Columns.neverFires valid g45 (by decide)
  all_goals try exact Network.neverFires valid g45 (by decide)
  -- The initiator's run: Just Works with a peer that it recorded as `'NoInputNoOutput'`.
  have ltkI := link e1 17 (s := ltkIT) (t := mv "LTKI") rfl rfl
  obtain ⟨_,na1,nb1,_⟩ := ltkParts f127.sorted ρ.sorted (ltkI.trans ltk)
  have nb3 : cls (v π3 "Nb") = cls (fr τ "Nb") :=
    (link e3 15 (s := mv "Nb") (t := mv "Nb") rfl rfl).trans ((link e2 15 (s := mv "Nb") (t := mv "Nb") rfl rfl).trans nb1)
  have na4 : cls (fr π4 "Na") = cls (v τ "Na") :=
    (link e4 14 (s := fv "Na") (t := fv "Na") rfl rfl).trans ((link e3 14 (s := fv "Na") (t := fv "Na") rfl rfl).trans
      ((link e2 14 (s := fv "Na") (t := fv "Na") rfl rfl).trans na1))
  have cb := link e4 15 (s := mv "Cb") (t := mv "Cb") rfl rfl
  have eqCb := checked adm valid g48 R[48].actions[0] (List.getElem_mem ..) (mv "Cb")
    (.app "f4" [mv "DHpkR",.app "exp" [.pub "g",fv "skI"],mv "Nb",.pub "0"]) (by decide) (by decide) rfl
  have cap : cls (lit "NoInputNoOutput") = cls (v σ "IOCapabilityR") :=
    (link e4 6 (s := .pub "NoInputNoOutput") (t := mv "IOCapabilityR") rfl rfl).trans
      ((link e3 6 (s := mv "IOCapabilityR") (t := mv "IOCapabilityR") rfl rfl).trans
      ((link e2 6 (s := mv "IOCapabilityR") (t := mv "IOCapabilityR") rfl rfl).trans
      (link e1 6 (s := mv "IOCapabilityR") (t := mv "IOCapabilityR") rfl rfl)))
  have dh : cls (v π3 "DHpkR") = cls (v π1 "DHpkR") :=
    (link e3 10 (s := mv "DHpkR") (t := mv "DHpkR") rfl rfl).trans (link e2 10 (s := mv "DHpkR") (t := mv "DHpkR") rfl rfl)
  have mk := link e1 16 (s := .app "fst" [.app "f5" [mv "DHKeyI",fv "Na",mv "Nb",mv "MacAddI",mv "MacAddR"]])
    (t := mv "MacKeyI") rfl rfl
  obtain ⟨sI,pI,hsI,hpI,hkI⟩ := keyOf (initKey valid f127 R[127].premises[1] (List.getElem_mem ..))
    (by show initKeyed.contains R[127].premises[1].name = true; decide)
    (argOf (t := fv "skI") rfl π1) (argOf (t := mv "DHpkR") rfl π1) (argOf (t := mv "DHKeyI") rfl π1)
  have eqEb := checked adm valid θ R[129].actions[0] (List.getElem_mem ..) (mv "Eb")
    (.app "f6" [mv "MacKeyI",mv "Nb",fv "Na",mv "ra",mv "IOCapabilityR",mv "MacAddR",mv "MacAddI"])
    (by decide) (by decide) rfl
  -- The two nonces and their marks.
  obtain ⟨nbn,hnbn⟩ := ρ.sorted ⟨"Nb",.fresh⟩
  obtain ⟨nan,hnan⟩ := g45.sorted ⟨"Na",.fresh⟩
  let nb : Q := cls (fr τ "Nb")
  let na : Q := cls (fr π4 "Na")
  have nbFresh : cls (.fresh nbn) = nb := by show cls (.fresh nbn) = cls (τ ⟨"Nb",.fresh⟩); rw [hnbn]
  have naFresh : cls (.fresh nan) = na := by show cls (.fresh nan) = cls (π4 ⟨"Na",.fresh⟩); rw [hnan]
  -- The responder showed its nonce once, after receiving the initiator's nonce.
  obtain ⟨jr,rr,σr,grr,hrr,⟨pr,hpr,pnr,pcr⟩,qr,hqr,a,b,qn,qa⟩ := respReveal adm valid ρ
  have nbAlloc := l14Alloc valid grr hpr pnr pcr
  have naAt : (⟨"Fr",false,[na]⟩ : GFact FV PV E) ∈ (ex.seq[i4]'g45.within).1.premises := by
    rw [g45.same]
    exact List.mem_map_of_mem (List.getElem_mem (l := R[45].premises) (n := 1) (by decide))
  have reveal : ∀ {i r σ'}, i < i4 → Execution.Fired T ex i r σ' → r ∈ rules →
      (∀ p ∈ r.premises, safeP ex nb na (p.inst E σ')) →
      ∀ p ∈ r.premises, ∀ x ∈ Exposure.select l14Cols (p.inst E σ'), ∀ q,
        (view ex (mark nb) (mark na) x q).nm = false := by
    intro i r σ' _ fire hr pre p hp x hx q
    rw [Exposure.select_inst] at hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
    obtain ⟨pn,p14⟩ := selectL14 ht
    obtain ⟨_,⟨yn,ys⟩,hy,yf⟩ := consumeShape hr hp pn
    change ys = .fresh at yf
    subst yf
    rw [hy] at p14
    obtain rfl := Option.some.inj p14
    obtain ⟨n,hn⟩ := fire.sorted ⟨yn,.fresh⟩
    change (view ex (mark nb) (mark na) (cls (σ' ⟨yn,.fresh⟩)) q).nm = false
    rw [hn]
    change mark nb n = false
    cases hm : mark nb n
    · rfl
    exfalso
    have hm' : cls (.fresh n) = nb := of_decide_eq_true hm
    have x14 : (p.inst E σ').args[14]? = some nb := by
      rw [argOf hy σ',← hm']
      change some (cls (σ' ⟨yn,.fresh⟩)) = _
      rw [hn]
    obtain rfl := l14Unique valid fire grr hr hrr hp hpr pn pnr x14 pcr
    have mem : qr.inst E σr ∈ (r.inst E σ').premises := by
      rw [sameStep fire grr]
      exact List.mem_map_of_mem hqr
    obtain ⟨q',hq',eq'⟩ := List.mem_map.mp mem
    have sp := pre q' hq'
    rw [eq'] at sp
    have hl : pubColsP.lookup (qr.inst E σr).name = some [0] := by rw [qn]; rfl
    have sel : cls (pair a (pair b (v τ "Na"))) ∈ Exposure.select pubColsP (qr.inst E σr) := by
      unfold Exposure.select
      rw [hl]
      exact List.mem_filterMap.mpr ⟨0,List.mem_singleton_self 0,qa⟩
    have pub := (sp.1 _ sel) (true :: true :: [])
    rw [viewPairOf,viewPairOf] at pub
    change goodP (view ex (mark nb) (mark na) (cls (v τ "Na")) []) at pub
    rw [show cls (v τ "Na") = cls (.fresh nan) from na4.symm.trans naFresh.symm] at pub
    have := pub.2
    change mark na nan = false at this
    rw [show mark na nan = true from decide_eq_true naFresh] at this
    exact Bool.noConfusion this
  -- Up to the initiator's nonce, the commitment that it received is unmarked, so it names a device's share.
  have safeCb := before valid g45.within naAt nbAlloc reveal g45 (Nat.le_refl _) R[45].premises[2] (List.getElem_mem ..)
  have pubCb := (safeCb.1 _ (selectAt (cols := pubColsP) (by decide) (List.mem_singleton_self 0) (t := mv "Cb") rfl π4)) []
  have nmCb := pubCb.1
  rw [cb,eqCb] at nmCb
  change (view ex (mark nb) (mark na) (cls (.app "f4" [v π3 "DHpkR",.app "exp" [lit "g",fr π3 "skI"],v π3 "Nb",
    lit "0"])) []).nm = false at nmCb
  rw [viewF4,show cls (v π3 "Nb") = cls (.fresh nbn) from nb3.trans nbFresh.symm] at nmCb
  change (mark nb nbn && !(view ex (mark nb) (mark na) (cls (v π3 "DHpkR")) []).obs 1) = false at nmCb
  rw [show mark nb nbn = true from decide_eq_true nbFresh,Bool.true_and,Bool.not_eq_false'] at nmCb
  -- The initiator's MAC key is marked.
  have skI : Sk (view ex (mark nb) (mark na) (cls sI)) := by
    have := (premiseF valid (mark nb) (mark na) f127 R[127].premises[1] (List.getElem_mem ..)).2.2 _
      (selectAt (cols := skCols) (by decide) (List.mem_singleton_self 9) (t := fv "skI") rfl π1)
    rw [hsI] at this
    exact this
  have keyMarked : (view ex (mark nb) (mark na) (cls (v π1 "DHKeyI")) []).obs 0 = true := by
    rw [show cls (v π1 "DHKeyI") = cls (.app "exp" [pI,sI]) from hkI,viewExp,powerSk skI,← hpI]
    change (view ex (mark nb) (mark na) (cls (v π1 "DHpkR")) []).obs 1 = true
    rw [← dh]
    exact nmCb
  -- The MAC that the initiator received is public, but it is marked.
  have safeIn := premiseF valid (mark nb) (mark na) θ R[129].premises[1] (List.getElem_mem ..)
  have pubIn := (safeIn.1 _ (selectAt (cols := pubColsF) (by decide) (List.mem_singleton_self 0)
    (t := .app "pair" [mv "MacAddR",.app "pair" [mv "MacAddI",mv "Eb"]]) rfl σ)) (true :: true :: [])
  change goodF (view ex (mark nb) (mark na) (cls (pair (v σ "MacAddR") (pair (v σ "MacAddI") (v σ "Eb"))))
    [true,true]) at pubIn
  rw [viewPairOf,viewPairOf] at pubIn
  change goodF (view ex (mark nb) (mark na) (cls (v σ "Eb")) []) at pubIn
  have obs := pubIn.2
  change cls (v σ "Eb") = cls (.app "f6" [v σ "MacKeyI",v σ "Nb",fr σ "Na",v σ "ra",
    v σ "IOCapabilityR",v σ "MacAddR",v σ "MacAddI"]) at eqEb
  rw [eqEb] at obs
  rw [Keys.viewF6,← cap,notKD "NoInputNoOutput" (by decide)] at obs
  simp only [Bool.false_eq_true,↓reduceIte] at obs
  change (view ex (mark nb) (mark na) (cls (v σ "MacKeyI")) []).obs 0 = false at obs
  change cls (.app "fst" [.app "f5" [v π1 "DHKeyI",fr π1 "Na",v π1 "Nb",v π1 "MacAddI",v π1 "MacAddR"]]) =
    cls (v σ "MacKeyI") at mk
  rw [← mk] at obs
  rw [viewFst,viewF5] at obs
  change (view ex (mark nb) (mark na) (cls (v π1 "DHKeyI")) []).obs 0 = false at obs
  rw [keyMarked] at obs
  exact Bool.noConfusion obs

end

/-- When both devices state `FSecAuthLTK` for one key, and both agree on it, the network never
learns the key. -/
theorem proof : BLE_SC_JW_NC_PE_OOB.SecAuthLTK := by
  intro tr adm _ _ I _ Rr _ L _ ti tj ⟨fi,fj⟩ ⟨a5,a6⟩ ⟨tk,kn⟩
  obtain ⟨ex,valid,rfl⟩ := adm.1
  obtain ⟨_,σ,_,τ,θ,ρ,hσ,hτ⟩ := matched adm valid fi fj a5 a6
  obtain ⟨_,π,f127,e1,path⟩ := initPath adm valid θ
  rcases path with ⟨_,_,f64,e2⟩ | ⟨_,_,f50,e2⟩
  · have kn' : ex.trace.actionOccursAt (row "K" [cls (v σ "LTKI")]) tk := by rw [hσ]; exact kn
    exact ncSecret adm valid θ f127 e1 f64 e2 (respNotDisplayOnly adm valid ρ) kn'
  · exact jwSecret adm valid θ f127 e1 f50 e2 ρ (hσ.trans hτ.symm)

#tamarin_check_axioms proof

end BLE_SC_JW_NC_PE_OOB.SecAuthLTK
