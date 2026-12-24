import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.Options
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace composition_spdm_fix.Options
open Tamarin.Semantics
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
variable {tr : Trace FV PV E} {i : Rat} {tid oid peer pk : MsgE FV PV E}

theorem certificate (adm : T.IsAdmissibleTrace tr)
    (seen : tr.actionOccursAt (row "ReceiveCertificate2" [tid,oid,peer,pk]) i) :
    ∃ cert : Msg FV PV, cert.Built T.sig ∧
      tr.actionOccursAt (row "FinishCertificate" [tid,oid,peer,pk,cls cert]) i := by
  obtain ⟨ep,he,σ,fire,eq⟩ := T.firing_of_action adm.1 seen
  change ep ∈ [(R[20],R[20].actions[7])] at he
  obtain rfl := List.mem_singleton.mp he
  have data := congrArg (fun f : GFact FV PV E => f.args) eq
  change [cls (σ ⟨"tid",.fresh⟩),cls (σ ⟨"oid",.fresh⟩),cls (σ ⟨"oidR",.fresh⟩),
    cls (.app "pk" [σ ⟨"ltk",.fresh⟩])] = [tid,oid,peer,pk] at data
  simp only [List.cons.injEq,and_true] at data
  obtain ⟨rfl,rfl,rfl,rfl⟩ := data
  exact ⟨_,T.built_term (by intro h; contradiction) fire.sorted R[20].actions[0].args[4]
    (by decide +kernel),fire.action R[20].actions[0] (List.getElem_mem ..)⟩

private theorem neqEvent (adm : T.IsAdmissibleTrace tr) (name : String)
    (checkedEvent : (T.emitters name).all (fun ep =>
      ep.1.actions.contains ⟨"Neq",false,[ep.2.args.getD 3 (.pub "NULL"),.pub "NULL"]⟩ &&
      decide (3 < ep.2.args.length)) = true)
    (seen : tr.actionOccursAt (row name [tid,oid,peer,pk]) i) :
    tr.actionOccursAt (row "Neq" [pk,cls (.pub "NULL".toUTF8)]) i := by
  obtain ⟨ep,he,σ,fire,eq⟩ := T.firing_of_action adm.1 seen
  have ok := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checkedEvent ep he)
  have ne := fire.action _ (List.contains_iff_mem.mp ok.1)
  have bound := of_decide_eq_true ok.2
  have field := congrArg (fun f : GFact FV PV E => f.args[3]?) eq
  change (ep.2.args.map (fun x => cls (x.inst σ)))[3]? = some pk at field
  rw [List.getElem?_map,List.getElem?_eq_getElem bound,Option.map_some,Option.some.injEq] at field
  rw [← field]
  simp only [List.getD, List.getElem?_eq_getElem bound, Option.getD_some] at ne
  exact ne

theorem CertMeasOrdering.proof : composition_spdm_fix.CertMeasOrdering := by
  intro tr adm θ hθ
  have loop := InitOptionLoopBreaker.proof tr adm θ hθ
  have ne := adm.2 inequality.deep (List.getElem_mem (l := T.restrictions) (n := 10) (by decide)) θ hθ
  constructor
  · intro tid ht oid ho peer hp pk hk i seen
    have nonNull := ne pk hk (.pub "NULL".toUTF8) (.pub _) i
      (neqEvent adm "MeasurePk" (by decide +kernel) seen)
    obtain ⟨t,here,lt⟩ := loop.1 tid ht oid ho peer hp pk hk i ⟨seen,nonNull⟩
    obtain ⟨cert,hc,event⟩ := certificate adm here
    exact ⟨cert,hc,t,event,lt⟩
  · intro tid ht oid ho peer hp pk hk i seen
    have nonNull := ne pk hk (.pub "NULL".toUTF8) (.pub _) i
      (neqEvent adm "SuccessChallenge" (by decide +kernel) seen)
    obtain ⟨t,here,lt⟩ := loop.2.2.1 tid ht oid ho peer hp pk hk i ⟨seen,nonNull⟩
    obtain ⟨cert,hc,event⟩ := certificate adm here
    exact ⟨cert,hc,t,event,lt⟩

#tamarin_check_axioms CertMeasOrdering.proof
end composition_spdm_fix.Options
