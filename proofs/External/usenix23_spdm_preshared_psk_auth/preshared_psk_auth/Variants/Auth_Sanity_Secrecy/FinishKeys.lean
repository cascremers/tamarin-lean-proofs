import External.usenix23_spdm_preshared_psk_auth.preshared_psk_auth.Variants.Auth_Sanity_Secrecy.Finish

namespace spdm_psk_auth.Finish
open Tamarin.Semantics GroundExecution PskProtection
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

abbrev handshake (σ : GSubst FV PV) := v σ "handshake_secret"
abbrev derived (σ : GSubst FV PV) := mac (fresh σ "key") (lit "salt_o")
abbrev version (σ : GSubst FV PV) := v σ "version"
abbrev master (σ : GSubst FV PV) :=
  mac (kdf (handshake σ) (version σ) "derived") (lit "0_filled")
abbrev respRecord := R[20].actions[6].args[3]
abbrev initRecord := R[21].actions[6].args[3]
abbrev recv20 := R[20].premises[2].args[0]
abbrev recv21 := R[21].premises[3].args[0]
abbrev initHs := R[18].conclusions[0].args[9]
abbrev sentHs := (args (send 19))[1]!
abbrev initMac := (args (send 19))[0]!
abbrev recvMac := (args recv20)[0]!

private theorem shared {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ}
    (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    (name : p.name = "PSK") (key : (p.inst E σ).args[2]? = some (cls (fresh σ "key"))) :
    protectedValue ex (cls (derived σ)) = true := by
  have known := protectedKey valid fire p mem name key
  obtain ⟨n,value⟩ := fire.sorted ⟨"key",.fresh⟩
  change fresh σ "key" = .fresh n at value
  unfold derived
  rw [value] at known ⊢
  exact known

theorem initProtected {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[21] σ) : protectedValue ex (cls (handshake σ)) = true := by
  obtain ⟨src,hs,τ,j,_,prior,same⟩ := fire.origin valid R[21].premises[0] (List.getElem_mem ..)
  have stage := congrArg (fun f => f.args[15]?) same
  have field := congrArg (fun f => f.args[11]?) same
  change src ∈ [(R[13],R[13].conclusions[1]),(R[15],R[15].conclusions[0]),(R[19],R[19].conclusions[0])] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact (distinctFreeMessages (lit "START_KE") (lit "FINISH_KE") rfl rfl (by decide) (Option.some.inj stage)).elim
  · exact (distinctFreeMessages (lit "WAIT_KEY_RESP") (lit "FINISH_KE") rfl rfl (by decide) (Option.some.inj stage)).elim
  · change some (cls (derived τ)) = some (cls (handshake σ)) at field
    rw [← Option.some.inj field]
    exact shared valid prior R[19].premises[1] (List.getElem_mem ..) rfl rfl

theorem respProtected {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[20] σ) :
    protectedValue ex (cls (v σ "init_handshake_secret")) = true ∧
    ∃ th, cls (v σ "init_handshake_secret") = cls (kdf (handshake σ) th "init_hs_data") := by
  obtain ⟨src,hs,τ,j,_,prior,same⟩ := fire.origin valid R[20].premises[0] (List.getElem_mem ..)
  have stage := congrArg (fun f => f.args[14]?) same
  have field := congrArg (fun f => f.args[10]?) same
  have key := congrArg (fun f => f.args[9]?) same
  change src ∈ [(R[14],R[14].conclusions[1]),(R[18],R[18].conclusions[0])] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact (distinctFreeMessages (lit "START_KE") (lit "AFTER_KE") rfl rfl (by decide) (Option.some.inj stage)).elim
  · change some (cls (derived τ)) = some (cls (handshake σ)) at field
    change some (cls (initHs.inst τ)) = some (cls (v σ "init_handshake_secret")) at key
    rw [← Option.some.inj key]
    refine ⟨shared valid prior R[18].premises[1] (List.getElem_mem ..) rfl rfl,((args initHs)[1]!).inst τ,?_⟩
    exact Msg.cls_eq_iff.mpr (EqE.cong "hkdf" [] [((args initHs)[1]!).inst τ,lit "init_hs_data"]
      (Msg.cls_eq_iff.mp (Option.some.inj field)))

private theorem clash {a b} (h : cls (pair (lit "Finish") a) = cls (pair (lit "Finish_Resp") b)) : False :=
  distinctFreeMessages _ _ rfl rfl (by decide) (parts h).1

theorem responder {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (accept : Execution.Fired T ex i R[20] σ) :
    ∃ τ j, j < i ∧ Execution.Fired T ex j R[19] τ ∧
      cls (derived τ) = cls (handshake σ) ∧ cls (initMac.inst τ) = cls (recvMac.inst σ) := by
  obtain ⟨secret,th,eq⟩ := respProtected valid accept
  rcases received valid accept R[20].premises[2] (List.getElem_mem ..) recv20 (by decide +kernel)
    (by decide +kernel) (Or.inl rfl) rfl secret with ⟨τ,j,lt,made,same⟩ | ⟨τ,j,lt,made,same⟩
  · have key : cls (sentHs.inst τ) = cls (v σ "init_handshake_secret") :=
      (List.cons.inj (List.cons.inj same).2).1
    exact ⟨τ,j,lt,made,(kdfParts (key.trans eq)).1,(List.cons.inj same).1⟩
  · exact (clash (List.cons.inj same).1.symm).elim

theorem initiator {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (accept : Execution.Fired T ex i R[21] σ) :
    ∃ τ j, j < i ∧ Execution.Fired T ex j R[20] τ ∧ cls (handshake τ) = cls (handshake σ) ∧
      cls (respRecord.inst τ) = cls (initRecord.inst σ) := by
  have secret : protectedValue ex (cls (kdf (master σ) (initRecord.inst σ) "resp_app_data")) = true :=
    initProtected valid accept
  rcases received valid accept R[21].premises[3] (List.getElem_mem ..) recv21 (by decide +kernel)
    (by decide +kernel) (Or.inr rfl) rfl secret with ⟨τ,j,lt,made,same⟩ | ⟨τ,j,lt,made,same⟩
  · exact (clash (List.cons.inj same).1).elim
  · have key : cls (kdf (master τ) (respRecord.inst τ) "resp_app_data") =
        cls (kdf (master σ) (initRecord.inst σ) "resp_app_data") := (List.cons.inj (List.cons.inj same).2).1
    obtain ⟨ms,record⟩ := kdfParts key
    exact ⟨τ,j,lt,made,(kdfParts (macParts ms).1).1,record⟩

end spdm_psk_auth.Finish
