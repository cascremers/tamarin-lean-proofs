import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.PskProtection

namespace composition_spdm_fix.PskProtection
open Tamarin.Semantics GroundExecution TupleTags
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
variable {ex : Exe}

theorem origin (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i r σ} (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm)
    (mem : p ∈ r.premises) (col : Nat) (phase : String)
    (stage : (⟨col,[],phase⟩ : Tag).holds (p.inst E σ).args)
    (mode : (⟨col+1,[],"TRUE"⟩ : Tag).holds (p.inst E σ).args) :
    ∃ ep ∈ (T.producers p.name).filter (fun ep =>
      (⟨col,[],phase⟩ : Tag).fits ep.2 && (⟨col+1,[],"TRUE"⟩ : Tag).fits ep.2),
      ∃ τ j, Execution.Fired T ex j ep.1 τ ∧ ep.2.inst E τ = p.inst E σ := by
  obtain ⟨ep,he,τ,j,_,prior,eq⟩ := fire.origin valid p mem
  exact ⟨ep,List.mem_filter.mpr ⟨he,Bool.and_eq_true_iff.mpr
    ⟨fits _ _ τ (eq ▸ stage),fits _ _ τ (eq ▸ mode)⟩⟩,τ,j,prior,eq⟩

private def field (n : Nat) (f : GFact FV PV E) := f.args[n]?

theorem secret_major_resp_sidePSK.proof : composition_spdm_fix.secret_major_resp_sidePSK := by
  intro tr adm θ _ sid _ tid _ oidI _ oidR _ secret _ t event ⟨u,known⟩
  obtain ⟨ex,valid,rfl⟩ := adm.1
  have clear := network valid (k := cls secret) known
  obtain ⟨ep,he,σ,i,fire,_,eq⟩ := Execution.fired_of_action valid
    (f := ⟨"SesssionMajorSecretRespPSK",false,[cls sid,cls tid,cls oidI,cls oidR,cls secret]⟩) event
  change ep ∈ [(R[52],R[52].actions[10])] at he
  obtain rfl := List.mem_singleton.mp he
  have mode := checkFlag adm (fire.firingAt valid) R[52].actions[13] (List.getElem_mem ..) rfl
  obtain ⟨src,hs,τ,j,prior,same⟩ := origin valid fire R[52].premises[0] (List.getElem_mem ..)
    14 "AFTER_KE" rfl (congrArg some mode)
  change src ∈ [(R[49],R[49].conclusions[0])] at hs
  obtain rfl := List.mem_singleton.mp hs
  have key := protectedKey valid prior R[49].premises[1] (List.getElem_mem ..) rfl
    (k := cls (τ ⟨"key",.fresh⟩)) rfl
  have fromKey := (congrArg (field 10) same).trans (congrArg (field 4) eq)
  change some (cls (.app "hmac" [τ ⟨"key",.fresh⟩,.pub "salt_o".toUTF8])) = some (cls secret) at fromKey
  rw [← Option.some.inj fromKey] at clear
  exact Bool.noConfusion (clear.symm.trans key)

#tamarin_check_axioms secret_major_resp_sidePSK.proof

/-- A requester waiting in PSK mode has no ephemeral private key. The
certificate and shared-PK receive rules both require a fresh one. -/
theorem notDH (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i r σ} (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm)
    (mem : p ∈ r.premises) (name : p.name = "KeyExchangeInit")
    (stage : (⟨16,[],"WAIT_KEY_RESP"⟩ : Tag).holds (p.inst E σ).args)
    (mode : (⟨17,[],"TRUE"⟩ : Tag).holds (p.inst E σ).args)
    (privateKey : field 9 (p.inst E σ) = some (cls (σ ⟨"privKey",.fresh⟩))) : False := by
  obtain ⟨src,hs,τ,j,_,same⟩ := origin valid fire p mem 16 "WAIT_KEY_RESP" stage mode
  rw [name] at hs
  change src ∈ [(R[46],R[46].conclusions[0])] at hs
  obtain rfl := List.mem_singleton.mp hs
  have impossible := Option.some.inj ((congrArg (field 9) same).trans privateKey)
  change cls (.pub "NULL".toUTF8) = cls (σ ⟨"privKey",.fresh⟩) at impossible
  obtain ⟨n,value⟩ := fire.sorted ⟨"privKey",.fresh⟩
  rw [value] at impossible
  cases TamarinDyLean.freeMessage_injective Transcripts.laws.ok (by decide) rfl rfl impossible

theorem secret_major_init_sidePSK.proof : composition_spdm_fix.secret_major_init_sidePSK := by
  intro tr adm θ _ sid _ tid _ oidI _ oidR _ secret _ t event ⟨u,known⟩
  obtain ⟨ex,valid,rfl⟩ := adm.1
  have clear := network valid (k := cls secret) known
  obtain ⟨ep,he,σ,i,fire,_,eq⟩ := Execution.fired_of_action valid
    (f := ⟨"SesssionMajorSecretInitPSK",false,[cls sid,cls tid,cls oidI,cls oidR,cls secret]⟩) event
  change ep ∈ [(R[53],R[53].actions[5])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨src,hs,τ,j,_,prior,same⟩ := fire.origin valid R[53].premises[0] (List.getElem_mem ..)
  let tag : Tag := ⟨16,[],"FINISH_PSK"⟩
  have hit : tag.holds (src.2.inst E τ).args := by rw [same]; rfl
  have candidate : src ∈ (T.producers "KeyExchangeInit").filter (fun p => tag.fits p.2) :=
    List.mem_filter.mpr ⟨hs,fits tag _ τ hit⟩
  change src ∈ [(R[51],R[51].conclusions[0])] at candidate
  obtain rfl := List.mem_singleton.mp candidate
  have flag := checkFlag adm (prior.firingAt valid) R[51].actions[9] (List.getElem_mem ..) rfl
  obtain ⟨q,hq,υ,k,source,h⟩ := origin valid prior R[51].premises[0] (List.getElem_mem ..)
    16 "AFTER_KE" rfl (congrArg some flag)
  have inherited := (congrArg (field 17) h).trans (congrArg some flag)
  have fromKey := (congrArg (field 12) h).trans ((congrArg (field 12) same).trans (congrArg (field 4) eq))
  change q ∈ [(R[33],R[33].conclusions[0]),(R[50],R[50].conclusions[0]),(R[56],R[56].conclusions[0])] at hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact notDH valid source R[33].premises[0] (List.getElem_mem ..) rfl rfl inherited rfl
  · have key := protectedKey valid source R[50].premises[1] (List.getElem_mem ..) rfl
      (k := cls (υ ⟨"key",.fresh⟩)) rfl
    change some (cls (.app "hmac" [υ ⟨"key",.fresh⟩,.pub "salt_o".toUTF8])) = some (cls secret) at fromKey
    rw [← Option.some.inj fromKey] at clear
    exact Bool.noConfusion (clear.symm.trans key)
  · exact notDH valid source R[56].premises[0] (List.getElem_mem ..) rfl rfl inherited rfl

#tamarin_check_axioms secret_major_init_sidePSK.proof
end composition_spdm_fix.PskProtection
