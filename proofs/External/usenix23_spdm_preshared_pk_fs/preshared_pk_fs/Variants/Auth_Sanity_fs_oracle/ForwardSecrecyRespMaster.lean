import External.usenix23_spdm_preshared_pk_fs.preshared_pk_fs.Variants.Auth_Sanity_fs_oracle.secretfirst

namespace spdm_pk_fs.ForwardSecrecyRespMaster
open Tamarin.Semantics GroundExecution spdm_pk_auth PeerCredentials SignedRecord StatePhases TupleTags

/-- The single-update restriction rules out every updated state as the
predecessor of this update. Its old key therefore comes from the handshake. -/
private theorem oldKey {tr : Trace FV PV E} (adm : spdm_pk_fs.deep.IsAdmissibleTrace tr)
    {t u r σ tid sid old} (fire : FiringAt T tr t r σ)
    (p : Fact TheoryTerm) (mem : p ∈ r.premises) (name : p.name = "AppDataKey")
    (role : (⟨11,[],"Resp"⟩ : Tag).holds (p.inst E σ).args)
    (thread : (p.inst E σ).args[1]? = some (cls tid))
    (session : (p.inst E σ).args[2]? = some (cls sid))
    (secret : (p.inst E σ).args[7]? = some old)
    (current : tr.actionOccursAt (row "OnlyOnceResp" [cls tid,cls sid]) t)
    (bt : tid.Built T.sig) (bs : sid.Built T.sig)
    (known : tr.actionOccursAt (row "K" [old]) u) : False := by
  obtain ⟨ep,he,τ,j,lt,made,eq⟩ := fire.origin p mem
  have fit := (⟨11,[],"Resp"⟩ : Tag).fits_of_holds signature.fstEq signature.sndEq signature.literals ep.2 τ (eq ▸ role)
  rw [name] at he
  have source : ep ∈ (T.producers "AppDataKey").filter (fun a => (⟨11,[],"Resp"⟩ : Tag).fits a.2) := List.mem_filter.mpr ⟨he,fit⟩
  change ep ∈ [(R[18],R[18].conclusions[0]),(R[23],R[23].conclusions[0]),(R[25],R[25].conclusions[0]),(R[26],R[26].conclusions[0])] at source
  have noPrior (seen : tr.actionOccursAt (row "OnlyOnceResp" [cls tid,cls sid]) j) : False := by
    let b : GroundBindings T.sig := {}
    let θ : Valuation FV PV := ⟨b.subst,fun _ => 0⟩
    have once := adm.2 singleKeyUpdateResp.deep
      (List.getElem_mem (l := spdm_pk_fs.deep.restrictions) (n := 10) (by decide)) θ b.sorted
    exact (Rat.ne_of_lt lt) (once tid bt sid bs j t ⟨seen,current⟩)
  have th := (col eq 1).trans thread
  have se := (col eq 2).trans session
  have key := (col eq 7).trans secret
  simp only [List.mem_cons,List.not_mem_nil,or_false] at source
  rcases source with rfl|rfl|rfl|rfl
  · rw [← Option.some.inj key] at known
    exact secretfirst.unknown (unrestricted adm)
      (tid := cls (fresh τ "tidR")) (sid := cls (fresh τ "sid")) (bsid := cls (v τ "bindSid"))
      (i := cls (fresh τ "oidI")) (r := cls (fresh τ "oidR"))
      (made.action R[18].actions[11] (List.getElem_mem ..)) known
  · apply noPrior
    rw [← Option.some.inj th,← Option.some.inj se]
    exact made.action R[23].actions[9] (List.getElem_mem ..)
  · apply noPrior
    rw [← Option.some.inj th,← Option.some.inj se]
    exact made.action R[25].actions[10] (List.getElem_mem ..)
  · apply noPrior
    rw [← Option.some.inj th,← Option.some.inj se]
    exact made.action R[26].actions[10] (List.getElem_mem ..)

theorem proof : spdm_pk_fs.ForwardSecrecyRespMaster := by
  intro tr adm θ _ tid bt sid bs bind _ i _ r _ x _ y _ t u ⟨event,known,_⟩
  obtain ⟨ep,he,σ,fire,eq⟩ := T.firing_of_action (unrestricted adm).1
    (f := row "OwnKeyUpdateR" [cls tid,cls sid,cls bind,cls i,cls r,cls x,cls y]) event
  change ep ∈ [(R[25],R[25].actions[7]),(R[26],R[26].actions[7])] at he
  have th := col eq 0
  have se := col eq 1
  have key := col eq 5
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  apply False.elim
  rcases he with rfl|rfl
  · apply oldKey adm fire R[25].premises[0] (List.getElem_mem ..) rfl rfl
      th se key _ bt bs known
    have th := Option.some.inj th
    have se := Option.some.inj se
    change cls (fresh σ "tid") = cls tid at th
    change cls (fresh σ "sid") = cls sid at se
    rw [← th,← se]
    exact fire.action R[25].actions[10] (List.getElem_mem ..)
  · apply oldKey adm fire R[26].premises[0] (List.getElem_mem ..) rfl rfl
      th se key _ bt bs known
    have th := Option.some.inj th
    have se := Option.some.inj se
    change cls (fresh σ "tid") = cls tid at th
    change cls (fresh σ "sid") = cls sid at se
    rw [← th,← se]
    exact fire.action R[26].actions[10] (List.getElem_mem ..)

#tamarin_check_axioms proof
end spdm_pk_fs.ForwardSecrecyRespMaster
