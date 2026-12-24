import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.PskFinish
import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.PskSecrets
import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.Signatures

namespace composition_spdm_fix.PskFinish
open Tamarin.Semantics GroundExecution PskProtection TupleTags
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
variable {ex : Exe}

abbrev hs (σ : GSubst FV PV) := v σ "handshake_secret"
abbrev directional (σ : GSubst FV PV) := v σ "init_handshake_secret"
abbrev derived (σ : GSubst FV PV) := mac (fresh σ "key") (lit "salt_o")
abbrev field (i : Nat) (f : GFact FV PV E) := f.args[i]?
abbrev Keys (ex : Exe) (σ : GSubst FV PV) :=
  protectedValue ex (cls (hs σ)) = true ∧
  protectedValue ex (cls (directional σ)) = true ∧
  ∃ hash, cls (directional σ) = cls (kdf (hs σ) hash "init_hs_data")

theorem shared (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ}
    (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    (name : p.name = "PSK") (key : field 2 (p.inst E σ) = some (cls (fresh σ "key"))) :
    protectedValue ex (cls (derived σ)) = true := by
  have known := protectedKey valid fire p mem name key
  obtain ⟨n,value⟩ := fire.sorted ⟨"key",.fresh⟩
  change fresh σ "key" = .fresh n at value
  unfold derived
  rw [value] at known ⊢
  exact known

private theorem fromKey {σ τ : GSubst FV PV} {hash : Message}
    (prot : protectedValue ex (cls (derived τ)) = true)
    (secret : cls (derived τ) = cls (hs σ))
    (dk : cls (kdf (derived τ) hash "init_hs_data") = cls (directional σ)) : Keys ex σ := by
  refine ⟨secret ▸ prot,?_,hash,?_⟩
  · rw [← dk]
    exact prot
  · exact dk.symm.trans (Msg.cls_eq_iff.mpr (EqE.cong "hkdf" [lit "pre_psk"] [hash,lit "init_hs_data"]
      (Msg.cls_eq_iff.mp secret)))

theorem responderKeys (valid : ex.Valid T.sig T.protocolAndDeductionRules) (adm : T.IsAdmissibleTrace ex.trace)
    {i σ} (fire : Execution.Fired T ex i R[52] σ) : Keys ex σ := by
  have mode := checkFlag adm (fire.firingAt valid) R[52].actions[13] (List.getElem_mem ..) rfl
  obtain ⟨src,hh,τ,j,prior,same⟩ := origin valid fire R[52].premises[0] (List.getElem_mem ..)
    14 "AFTER_KE" rfl (congrArg some mode)
  change src ∈ [(R[49],R[49].conclusions[0])] at hh
  obtain rfl := List.mem_singleton.mp hh
  exact fromKey (shared valid prior R[49].premises[1] (List.getElem_mem ..) rfl rfl)
    (Option.some.inj (congrArg (field 10) same)) (Option.some.inj (congrArg (field 9) same))

theorem initiatorKeys (valid : ex.Valid T.sig T.protocolAndDeductionRules) (adm : T.IsAdmissibleTrace ex.trace)
    {i σ} (fire : Execution.Fired T ex i R[51] σ) : Keys ex σ := by
  have flag := checkFlag adm (fire.firingAt valid) R[51].actions[9] (List.getElem_mem ..) rfl
  obtain ⟨q,hq,τ,k,source,h⟩ := origin valid fire R[51].premises[0] (List.getElem_mem ..)
    16 "AFTER_KE" rfl (congrArg some flag)
  have inherited := (congrArg (field 17) h).trans (congrArg some flag)
  change q ∈ [(R[33],R[33].conclusions[0]),(R[50],R[50].conclusions[0]),(R[56],R[56].conclusions[0])] at hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (notDH valid source R[33].premises[0] (List.getElem_mem ..) rfl rfl inherited rfl).elim
  · exact fromKey (shared valid source R[50].premises[1] (List.getElem_mem ..) rfl rfl)
      (Option.some.inj (congrArg (field 12) h)) (Option.some.inj (congrArg (field 11) h))
  · exact (notDH valid source R[56].premises[0] (List.getElem_mem ..) rfl rfl inherited rfl).elim

theorem protectedFinish (valid : ex.Valid T.sig T.protocolAndDeductionRules) (adm : T.IsAdmissibleTrace ex.trace)
    {i σ} (fire : Execution.Fired T ex i R[53] σ) : protectedValue ex (cls (hs σ)) = true := by
  obtain ⟨src,hh,τ,j,_,prior,same⟩ := fire.origin valid R[53].premises[0] (List.getElem_mem ..)
  let tag : Tag := ⟨16,[],"FINISH_PSK"⟩
  have hit : tag.holds (src.2.inst E τ).args := by rw [same]; rfl
  have candidate : src ∈ (T.producers "KeyExchangeInit").filter (fun p => tag.fits p.2) :=
    List.mem_filter.mpr ⟨hh,fits tag _ τ hit⟩
  change src ∈ [(R[51],R[51].conclusions[0])] at candidate
  obtain rfl := List.mem_singleton.mp candidate
  have eq := Option.some.inj (congrArg (field 12) same)
  change cls (hs τ) = cls (hs σ) at eq
  exact eq ▸ (initiatorKeys valid adm prior).1

end composition_spdm_fix.PskFinish
