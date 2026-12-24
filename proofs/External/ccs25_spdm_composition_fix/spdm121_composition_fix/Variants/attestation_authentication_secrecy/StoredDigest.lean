import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.Stored
import TamarinDyLean.ProtocolProofs.FreshDetermines
import TamarinDyLean.ProtocolProofs.Coaction

namespace composition_spdm_fix.Stored
open Tamarin.Semantics GroundExecution Options
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
variable {tr : Trace FV PV E} {i j t : Rat} {peer pk digest root : MsgE FV PV E}

/-- The root premise comes from a strictly earlier creation. The single-root
restriction identifies its time and the unique action identifies its key. -/
theorem rootBefore (adm : T.IsAdmissibleTrace tr) {r σ}
    (seen : tr.actionOccursAt (row "CreateRootCert" [root]) j) (fire : FiringAt T tr t r σ)
    (p : Fact TheoryTerm) (mem : p ∈ r.premises) (name : p.name = "RootCert")
    {key : MsgE FV PV E} (field : (p.inst E σ).args[0]? = some key) :
    j < t ∧ root = key := by
  obtain ⟨ep,he,τ,u,lt,prior,eq⟩ := fire.origin p mem
  rw [name] at he
  change ep ∈ [(R[0],R[0].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have event := prior.action R[0].actions[0] (List.getElem_mem ..)
  have once := Theory.coaction_prefix adm.1 "CreateRootCert" "RootOnce" 0 (by decide +kernel) seen
  let b : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨b.subst,fun _ => 0⟩
  have unique := adm.2 SingleRootCert.deep (List.getElem_mem (l := T.restrictions) (n := 3)
    (by decide)) θ b.sorted
  obtain rfl : j = u := unique j u ⟨once,prior.action R[0].actions[1] (List.getElem_mem ..)⟩
  have same := Theory.sameTimeAction adm.1 "CreateRootCert" (by decide +kernel) rfl rfl seen event
  have h := congrArg (fun f : GFact FV PV E => f.args[0]?) same
  have k := congrArg (fun f : GFact FV PV E => f.args[0]?) eq
  exact ⟨lt,Option.some.inj (h.trans (k.trans field))⟩

private theorem eqEvent (adm : T.IsAdmissibleTrace tr) {r σ} (fire : FiringAt T tr t r σ)
    (a : Fact TheoryTerm) (mem : a ∈ r.actions) (x y : TheoryTerm)
    (hx : x.declared T.sig = true) (hy : y.declared T.sig = true)
    (shape : a = ⟨"Eq",false,[x,y]⟩) : cls (x.inst σ) = cls (y.inst σ) := by
  let b : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨b.subst,fun _ => 0⟩
  have eq := adm.2 equality.deep (List.getElem_mem (l := T.restrictions) (n := 9) (by decide)) θ b.sorted
  have seen := fire.action a mem
  rw [shape] at seen
  exact Msg.cls_eq_iff.mpr (eq _ (T.built_term (by intro h; contradiction) fire.sorted x hx)
    _ (T.built_term (by intro h; contradiction) fire.sorted y hy) t seen)

noncomputable def hashCert (peer pk root : MsgE FV PV E) :=
  MsgE.applySym "h" [MsgE.applySym "sign" [MsgE.applySym "pair" [peer,pk],root]]

theorem storedDigest (adm : T.IsAdmissibleTrace tr) (stored : Installed tr i peer pk digest)
    (seen : tr.actionOccursAt (row "CreateRootCert" [root]) j) :
    j < i ∧ digest = hashCert peer pk root := by
  obtain ⟨σ,t,le,⟨fire,rfl,rfl,rfl⟩ | ⟨fire,rfl,rfl,rfl⟩⟩ := stored
  · have ⟨lt,eq⟩ := rootBefore adm seen fire R[20].premises[1] (List.getElem_mem ..) rfl
      (key := cls (σ ⟨"rootkey",.fresh⟩)) rfl
    have d := eqEvent adm fire R[20].actions[9] (List.getElem_mem ..)
      R[20].actions[9].args[0] R[20].actions[9].args[1] (by decide +kernel) (by decide +kernel) rfl
    refine ⟨Std.lt_of_lt_of_le lt le,d.symm.trans ?_⟩
    rw [eq]
    change cls (.app "h" [.app "sign" [.app "pair" [_,.app "pk" [_]],_]]) = _
    simp only [hashCert,cls,Msg.cls_app,List.map_cons,List.map_nil]
    rfl
  · have ⟨lt,eq⟩ := rootBefore adm seen fire R[37].premises[1] (List.getElem_mem ..) rfl
      (key := cls (σ ⟨"rootKey",.fresh⟩)) rfl
    have d := eqEvent adm fire R[37].actions[6] (List.getElem_mem ..)
      R[37].actions[6].args[0] R[37].actions[6].args[1] (by decide +kernel) (by decide +kernel) rfl
    refine ⟨Std.lt_of_lt_of_le lt le,d.symm.trans ?_⟩
    rw [eq]
    change cls (.app "h" [.app "sign" [.app "pair" [_,.app "pk" [_]],_]]) = _
    simp only [hashCert,cls,Msg.cls_app,List.map_cons,List.map_nil]
    rfl

theorem rootCert_before_Icert.proof : composition_spdm_fix.rootCert_before_Icert := by
  intro tr adm θ _ tid _ oid _ peer _ digest _ pk _ root _ i j h
  exact (storedDigest adm (fromRequester adm h.1 (fun e => h.2.2 (Msg.cls_eq_iff.mp e))) h.2.1).1

theorem rootCert_before_Rcert.proof : composition_spdm_fix.rootCert_before_Rcert := by
  intro tr adm θ _ tid _ peer _ oid _ digest _ pk _ root _ i j h
  exact (storedDigest adm (fromResponder adm h.1 (fun e => h.2.2 (Msg.cls_eq_iff.mp e))) h.2.1).1

private theorem hashEq {peer pk root digest : Message}
    (eq : cls digest = hashCert (cls peer) (cls pk) (cls root)) :
    cls digest = cls (.app "h" [.app "sign" [.app "pair" [peer,pk],root]]) := by
  rw [eq]
  simp only [hashCert,cls,Msg.cls_app,List.map_cons,List.map_nil]

theorem init_stored_cert.proof : composition_spdm_fix.init_stored_cert := by
  intro tr adm θ _ tid _ oid _ peer _ digest _ pk _ root _ i j h
  have installedKey := fromRequester adm h.1 (fun e => h.2.2.2 (Msg.cls_eq_iff.mp e))
  exact Msg.cls_eq_iff.mp (hashEq (storedDigest adm installedKey h.2.1).2)

theorem resp_stored_cert.proof : composition_spdm_fix.resp_stored_cert := by
  intro tr adm θ _ tid _ peer _ oid _ digest _ pk _ root _ i j h
  have installedKey := fromResponder adm h.1 (fun e => h.2.2.2 (Msg.cls_eq_iff.mp e))
  exact Msg.cls_eq_iff.mp (hashEq (storedDigest adm installedKey h.2.1).2)

#tamarin_check_axioms rootCert_before_Icert.proof
#tamarin_check_axioms rootCert_before_Rcert.proof
#tamarin_check_axioms init_stored_cert.proof
#tamarin_check_axioms resp_stored_cert.proof
end composition_spdm_fix.Stored
