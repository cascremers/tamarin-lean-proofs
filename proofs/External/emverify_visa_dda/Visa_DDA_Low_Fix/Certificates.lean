import External.emverify_visa_dda.Visa_DDA_Low_Fix.SignedRecords

namespace Visa_DDA_Low_Fix.Certificates
open Tamarin.Semantics GroundExecution CorpusLarge.Visa SigningRegistration SignedRecords
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

abbrev packet := R[48].premises[1]
private def args : TheoryTerm → List TheoryTerm | .app _ xs => xs | _ => []
abbrev checkAt (n : Nat) := (R[48].actions[n]?.getD R[48].actions[0])
def payload (n : Nat) := (args (checkAt n).args[0]!)[1]!
abbrev lit (x : String) : Message := .pub x.toUTF8
abbrev splitPair {a b c d : Message} (h : cls (pair a b) = cls (pair c d)) := parts m h

variable {ex : m.Exe} (adm : T.IsAdmissibleTrace ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include adm valid in
theorem checked {i σ} (fire : Execution.Fired T ex i R[48] σ) (n : Nat) (x k : Var)
    (bound : n < R[48].actions.length) (decl : (checkAt n).args[0]!.declared T.sig = true)
    (act : checkAt n = ⟨"Eq",false,[.app "verify" [.var x,payload n,.var k],.app "true" []]⟩)
    (rhs : (checkAt n).args[1]!.declared T.sig = true) :
    cls (.app "verify" [σ x,(payload n).inst σ,σ k]) = cls (.app "true" []) := by
  let b : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨b.subst,fun _ => 0⟩
  have law := adm.2 equal.deep (List.getElem_mem (l := T.restrictions) (n := 0) (by decide)) θ b.sorted
  have mem : checkAt n ∈ R[48].actions := by simp only [checkAt,List.getElem?_eq_getElem bound,Option.getD_some]; exact List.getElem_mem ..
  have seen := (fire.firingAt valid).action _ mem
  rw [act] at seen decl rhs
  exact Msg.cls_eq_iff.mpr (law _ (T.built_term (by intro h; contradiction) fire.sorted _ decl) _
    (T.built_term (by intro h; contradiction) fire.sorted _ rhs) _ seen)

theorem replaceKey (sig data original issued : Message) (same : cls original = cls issued)
    (verified : cls (.app "verify" [sig,data,original]) = cls (.app "true" [])) :
    cls (.app "verify" [sig,data,issued]) = cls (.app "true" []) := by
  exact (Msg.cls_eq_iff.mpr (EqE.cong "verify" [sig,data] [] (Msg.cls_eq_iff.mp same.symm))).trans verified

include valid in
theorem rootKey {i σ} (fire : Execution.Fired T ex i R[48] σ) :
    ∃ j τ, Execution.Fired T ex j R[5] τ ∧ cls (pub τ "CA") = cls (pub σ "CA") ∧
      cls (v σ "pubkCA") = cls (pk (fr τ "privkCA")) := by
  obtain ⟨ep,he,τ,j,_,made,same⟩ := fire.origin valid R[48].premises[4] (List.getElem_mem ..)
  change ep ∈ [(R[5],R[5].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have f := congrArg Fact.args same
  have key := (splitPair (splitPair (splitPair (splitPair (Option.some.inj (col f 1))).1).2).2).1
  exact ⟨j,τ,made,Option.some.inj (col f 0),key.symm⟩

include adm valid in
theorem bankKey {i σ} (fire : Execution.Fired T ex i R[48] σ) (clean : Clean m ex (cls (pub σ "CA"))) :
    ∃ j τ, Execution.Fired T ex j R[6] τ ∧ cls (pub τ "Bank") = cls (pub σ "Bank") ∧
      cls (v σ "pubkBank") = cls (pk (fr τ "privkBank")) := by
  obtain ⟨z,ρ,root,ca,certified⟩ := rootKey valid fire
  have issued : Execution.Fired T ex z Issuer.ca.site ρ := root
  have quiet : Clean m ex (cls (Issuer.ca.principal.inst ρ)) := ca ▸ clean
  obtain ⟨n,hn,τ,j,lt,made,role,data,key⟩ := signed valid issued quiet fire packet (List.getElem_mem ..)
    packet.args[0] (List.getElem_mem ..) ⟨"sign2",.msg⟩ (by decide +kernel) ((payload 1).inst σ)
    (replaceKey (v σ "sign2") _ _ _ certified (checked adm valid fire 1 ⟨"sign2",.msg⟩ ⟨"pubkCA",.msg⟩ (by decide) (by decide) rfl rfl))
  have choices : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try contradiction
  · exact (distinctFreeMessages (lit "01") (lit "02") rfl rfl (by decide) (splitPair data).1).elim
  · exact ⟨j,τ,made,(splitPair (splitPair data).2).1,(splitPair (splitPair (splitPair data).2).2).1.symm⟩

include adm valid in
theorem cardKey {i σ} (fire : Execution.Fired T ex i R[48] σ)
    (caClean : Clean m ex (cls (pub σ "CA"))) (bankClean : Clean m ex (cls (pub σ "Bank"))) :
    ∃ j τ, Execution.Fired T ex j R[39] τ ∧ cls (fr τ "PAN") = cls (fr σ "PAN") ∧
      cls (v σ "pubkCard") = cls (pk (fr τ "privkCard")) ∧ cls (pub τ "Bank") = cls (pub σ "Bank") := by
  obtain ⟨z,ρ,bank,id,certified⟩ := bankKey adm valid fire caClean
  have issued : Execution.Fired T ex z Issuer.bank.site ρ := bank
  have quiet : Clean m ex (cls (Issuer.bank.principal.inst ρ)) := id ▸ bankClean
  obtain ⟨n,hn,τ,j,lt,made,role,data,key⟩ := signed valid issued quiet fire packet (List.getElem_mem ..)
    packet.args[0] (List.getElem_mem ..) ⟨"sign3",.msg⟩ (by decide +kernel) ((payload 2).inst σ)
    (replaceKey (v σ "sign3") _ _ _ certified (checked adm valid fire 2 ⟨"sign3",.msg⟩ ⟨"pubkBank",.msg⟩ (by decide) (by decide) rfl rfl))
  have choices : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try contradiction
  · exact (distinctFreeMessages (lit "03") (lit "04") rfl rfl (by decide) (splitPair data).1).elim
  · have last := (splitPair (splitPair (splitPair data).2).2).2
    obtain ⟨b,hb⟩ := fire.sorted ⟨"Bank",.pub⟩
    change pub σ "Bank" = .pub b at hb
    change cls (pair _ _) = cls (pub σ "Bank") at last
    rw [hb] at last
    have ok : TamarinDyLean.SigOK T.sig := .of_fragment Replay.bytes_disjoint Replay.confluent (TamarinDyLean.parts_of_report Replay.fragment).1
    exact (TamarinDyLean.public_ne_free_app ok (by decide) b (f := "pair") (by decide) [_,_] (by decide : T.sig.hasSym "pair" 2 = true) last.symm).elim
  · have tail := splitPair (splitPair (splitPair data).2).2
    exact ⟨j,τ,made,(splitPair (splitPair data).2).1,tail.1.symm,tail.2⟩

end Visa_DDA_Low_Fix.Certificates
