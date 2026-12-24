import External.Shared.Visa.Cryptogram

namespace Mobile_Visa_EMV_with_MagicBytes.BankCryptograms
open Tamarin.Semantics GroundExecution CorpusLarge.Visa ConstructorOccurrence Exposure
abbrev m := Variant.mobile
abbrev T := m.T
abbrev R := T.rules
abbrev E := m.E
abbrev cls := m.cls
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192

private abbrev packet := R[30].premises[0]
private abbrev test := R[30].actions[1]
private def children : TheoryTerm → List TheoryTerm | .app _ xs => xs | _ => []
private abbrev body := (children test.args[1])[1]
private abbrev sites := sources m

abbrev Compromised (ex : m.Exe) := ∃ a : Message, a.Built T.sig ∧ ∃ t, ex.trace.actionOccursAt (row "Compromise" [cls a]) t

private theorem eqAC {ex : m.Exe} (adm : T.IsAdmissibleTrace ex.trace) {i r σ}
    (fire : Execution.Fired T ex i r σ) (valid : ex.Valid T.sig T.protocolAndDeductionRules) (mem : test ∈ r.actions) :
    cls (v σ "AC") = cls (call "MAC" (ks (fr σ "MK") (v σ "ATC")) (body.inst σ)) := by
  let b : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨b.subst,fun _ => 0⟩
  have law := adm.2 Mobile_Visa_EMV_with_MagicBytes.equal.deep (List.getElem_mem (l := T.restrictions) (n := 3) (by decide)) θ b.sorted
  exact Msg.cls_eq_iff.mpr (law _ (fire.sorted ⟨"AC",.msg⟩) _ (T.built_term (by intro h; contradiction) fire.sorted test.args[1]
    (by decide +kernel)) _ ((fire.firingAt valid).action test mem))

theorem authenticated {ex : m.Exe} (adm : T.IsAdmissibleTrace ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i r σ} (fire : Execution.Fired T ex i r σ) (wire : packet ∈ r.premises) (credential : shared ∈ r.premises)
    (testOK : test ∈ r.actions) (clean : ¬ Compromised ex) :
    ∃ j, j < ((i+1 : Nat) : Rat) ∧
      ex.trace.actionOccursAt (row "Card_PostGPONoCheckShort" [cls (fr σ "PAN"),cls (v σ "cardValidation"),cls (v σ "format"),cls (v σ "cardValue")]) j ∧
      ex.trace.actionOccursAt (row "Card_PostGPONoCheckShortest" [cls (fr σ "PAN"),cls (v σ "cardValue"),cls (v σ "format")]) j := by
  classical
  obtain ⟨owner,reg,ownerPan,ownerKey⟩ := fromShared (m := m) valid fire credential
  change cls (fr owner "PAN") = cls (fr σ "PAN") at ownerPan
  have quiet : Clean m ex (cls (fr owner "PAN")) := by
    rintro ⟨t,rev⟩
    rw [ownerPan] at rev
    exact clean ⟨_,T.built_term (by intro h; contradiction) fire.sorted (freshTerm "PAN") rfl,t,rev⟩
  let authkey := ks (fr σ "MK") (v σ "ATC")
  let data := body.inst σ
  let want := [cls authkey,cls data]
  have dirty := dirtyVariable (cryptoLaws m "MAC" (by decide) (exactArgs want)) (columns m)
    (σ := σ) (p := packet) (t := packet.args[3]) (v := ⟨"AC",.msg⟩) (by decide +kernel) (by decide +kernel)
    (args := [authkey,data]) (eqAC adm fire valid testOK) (decide_eq_true rfl)
  obtain ⟨ep,he,τ,j,lt,made,hit⟩ := cryptogramOrigin (m := m) valid reg quiet _ (v σ "ATC") data ownerKey.symm fire packet wire dirty
  change ep ∈ [sites[0],sites[1]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  all_goals
    have a := arguments_of_hit hit
    have k : cls (ks (fr τ "MK") (v τ "ATC")) = cls authkey := Option.some.inj (col a 0)
    have ksEq := (fFields m k).1
    obtain ⟨ρ,reg',pan,key⟩ := fromShared (m := m) valid made (List.getElem_mem (n := 1) (by decide))
    have samePAN : cls (fr τ "PAN") = cls (fr σ "PAN") := pan.symm.trans ((sameAccount valid reg' reg (key.trans (ksEq.trans ownerKey.symm))).trans ownerPan)
    have payload := Option.some.inj (col a 1)
    have iad := (parts m (parts m (parts m payload).2).2).2
    have cv := (parts m (parts m iad).2).2
    have auth : cls (v τ "CDCVM_noCDCVM") = cls (v σ "cardValidation") := (parts m (parts m cv).1).1
    have val : cls (v τ "valueType") = cls (v σ "cardValue") := (parts m (parts m cv).1).2
    have mode : cls (v τ "perceivedAppMode") = cls (v σ "format") := (parts m cv).2
    refine ⟨((j+1 : Nat) : Rat),by exact_mod_cast (show j+1 < i+1 by omega),?_⟩
    rw [← samePAN,← auth,← mode,← val]
  · exact ⟨(made.firingAt valid).action R[23].actions[5] (List.getElem_mem ..),(made.firingAt valid).action R[23].actions[6] (List.getElem_mem ..)⟩
  · exact ⟨(made.firingAt valid).action R[24].actions[6] (List.getElem_mem ..),(made.firingAt valid).action R[24].actions[7] (List.getElem_mem ..)⟩

end Mobile_Visa_EMV_with_MagicBytes.BankCryptograms
