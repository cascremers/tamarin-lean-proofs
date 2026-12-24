import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.Theory
import TamarinDyLean.ProtocolProofs.StateProvenance
import TamarinDyLean.Replay.Kernel

namespace composition_spdm_fix.Options
open Tamarin.Semantics CausalPredecessor
abbrev T := composition_spdm_fix.deep
abbrev R := T.rules
abbrev E := T.sig.equations
abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
abbrev row (n : String) (xs : List (MsgE FV PV E)) : GFact FV PV E := ⟨n,false,xs⟩
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

/- A requester either starts with a null key, clears the key on a digest
change, or installs a key when processing a certificate. All other state
transitions preserve the thread, both device identities and this key. -/
def keys : List TermProjection := [⟨"StateInit",false,[.arg 0,.arg 1,.arg 2,.arg 8]⟩]
def sources := [(R[6],R[6].conclusions[0]), (R[15],R[15].conclusions[0]),
  (R[20],R[20].conclusions[0])]

theorem checked : (T.protocolAndDeductionRules ++ [freshRule]).all
    (StateProvenance.check keys sources) = true := by decide +kernel

variable {tr : Trace FV PV E} {i : Rat} {tid oid peer pk : MsgE FV PV E}

theorem received
    (origin : ∃ ep ∈ sources, ∃ σ t, t < i ∧ FiringAt T tr t ep.1 σ ∧
      StateProvenance.key (KeyExpr.classAlgebra FV PV E) keys (ep.2.inst E σ) =
        some [tid,oid,peer,pk])
    (nonNull : pk ≠ cls (.pub "NULL".toUTF8)) :
    ∃ t, tr.actionOccursAt (row "ReceiveCertificate2" [tid,oid,peer,pk]) t ∧ t < i := by
  obtain ⟨ep,he,σ,t,lt,fire,data⟩ := origin
  simp only [sources,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl
  all_goals rw [StateProvenance.key_inst] at data
  · exact (nonNull (Option.some.inj (congrArg (fun xs => xs[3]?) (Option.some.inj data))).symm).elim
  · exact (nonNull (Option.some.inj (congrArg (fun xs => xs[3]?) (Option.some.inj data))).symm).elim
  · refine ⟨t,?_,lt⟩
    rw [← Option.some.inj data]
    exact fire.action R[20].actions[7] (List.getElem_mem ..)

theorem KeyExchangeLoopBreaker.proof : composition_spdm_fix.KeyExchangeLoopBreaker := by
  intro tr adm θ _ tid _ oid _ peer _ sid _ pk _ digest _ i h
  exact received (StateProvenance.ofAction (T := T)
    ⟨"IStartKEX2",false,[.arg 1,.arg 2,.arg 3,.arg 4]⟩ keys sources checked
    (by decide +kernel) adm.1 h.1 rfl (k := [cls tid,cls oid,cls peer,cls pk]) rfl)
    (fun eq => h.2 (Msg.cls_eq_iff.mp eq))

#tamarin_check_axioms KeyExchangeLoopBreaker.proof

theorem InitOptionLoopBreaker.proof : composition_spdm_fix.InitOptionLoopBreaker := by
  intro tr adm θ hθ
  refine ⟨?_,KeyExchangeLoopBreaker.proof tr adm θ hθ,?_,?_⟩
  · intro tid _ oid _ peer _ pk _ i h
    exact received (StateProvenance.ofAction (T := T)
      ⟨"MeasurePk",false,[.arg 0,.arg 1,.arg 2,.arg 3]⟩ keys sources checked
      (by decide +kernel) adm.1 h.1 rfl (k := [cls tid,cls oid,cls peer,cls pk]) rfl)
      (fun eq => h.2 (Msg.cls_eq_iff.mp eq))
  · intro tid _ oid _ peer _ pk _ i h
    exact received (StateProvenance.ofAction (T := T)
      ⟨"SuccessChallenge",false,[.arg 0,.arg 1,.arg 2,.arg 3]⟩ keys sources checked
      (by decide +kernel) adm.1 h.1 rfl (k := [cls tid,cls oid,cls peer,cls pk]) rfl)
      (fun eq => h.2 (Msg.cls_eq_iff.mp eq))
  · intro tid _ oid _ peer _ pk _ digest _ i h
    exact received (StateProvenance.ofAction (T := T)
      ⟨"ReceiveDigest2",false,[.arg 0,.arg 1,.arg 2,.arg 3]⟩ keys sources checked
      (by decide +kernel) adm.1 h.1 rfl (k := [cls tid,cls oid,cls peer,cls pk]) rfl)
      (fun eq => h.2 (Msg.cls_eq_iff.mp eq))

#tamarin_check_axioms InitOptionLoopBreaker.proof
end composition_spdm_fix.Options
