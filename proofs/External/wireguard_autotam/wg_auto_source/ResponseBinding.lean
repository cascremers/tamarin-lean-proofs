import External.wireguard_autotam.wg_auto_source.PeerBinding

namespace Wireguard.ResponseBinding
open Tamarin.Semantics StaticDH TagOrigin PacketFields PeerBinding
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private theorem certificate {ex : Exe} (adm : T.IsAdmissibleTrace ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i σ} (fire : Execution.Fired T ex i R[3] σ)
    (own : ¬ Leaked ex (cls (v σ "pk_i"))) (peer : ¬ Leaked ex (cls (v σ "pk_r"))) :
    ∃ τ j, j < i ∧ Execution.Fired T ex j R[9] τ ∧
      cls (offered 3 0 τ) = cls (received 3 6 0 σ) ∧ cls (offered 3 3 τ) = cls (received 3 6 3 σ) := by
  have inherited := HandshakeKeys.initiatorChain valid fire own peer
  have secret : Marked ex (received 3 6 0 σ) := by
    iterate 8 apply macLeft
    exact inherited
  have check := checked adm valid fire R[3].actions[6] (List.getElem_mem ..)
    R[3].actions[6].args[0] R[3].actions[6].args[1] (by decide +kernel) (by decide +kernel) rfl
  obtain ⟨ep,he,τ,j,lt,made,eq⟩ := origin valid fire R[3].premises[1] (List.getElem_mem ..)
    R[3].premises[1].args[0] (List.mem_singleton_self _) ⟨"r_encrypted_nothing",.msg⟩ (by decide +kernel)
    (k := received 3 6 0 σ) (n := lit "0") (c := PacketFields.null) (d := received 3 6 3 σ) check secret
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  all_goals have key := (List.cons.inj eq).1
  · exact (distinctFreeMessages (lit "2") (lit "3") (by decide) (by decide) (by decide)
    (parts (macParts key).2).2).elim
  · exact (distinctFreeMessages (lit "2") (lit "3") (by decide) (by decide) (by decide)
    (parts (macParts key).2).2).elim
  · have nonce := (List.cons.inj (List.cons.inj eq).2).1
    exact (distinct (a := lit "0") rfl (b := pair _ _) rfl nonce.symm).elim
  · exact ⟨τ,j,lt,made,key,(List.cons.inj (List.cons.inj (List.cons.inj eq).2).2).1⟩

private abbrev sendKey (seed : M) := StaticDH.mac (StaticDH.mac (StaticDH.mac seed (lit "1")) PacketFields.null) (lit "1")
private abbrev recvKey (seed : M) := StaticDH.mac (StaticDH.mac (StaticDH.mac seed (lit "1")) PacketFields.null)
  (pair (sendKey seed) (lit "2"))

private theorem keyCongr {x y : M} (h : cls x = cls y) :
    cls (sendKey x) = cls (sendKey y) ∧ cls (recvKey x) = cls (recvKey y) := by
  have macCongr {a b c d : M} (one : cls a = cls c) (two : cls b = cls d) :
      cls (StaticDH.mac a b) = cls (StaticDH.mac c d) := by
    change Msg.cls E (.app "hmac" [a,b]) = Msg.cls E (.app "hmac" [c,d])
    rw [Msg.cls_app,Msg.cls_app]
    change MsgE.applySym _ [cls a,cls b] = MsgE.applySym _ [cls c,cls d]
    rw [one,two]
  have derived := macCongr (macCongr h (rfl (a := cls (lit "1")))) (rfl (a := cls PacketFields.null))
  have first := macCongr derived (rfl (a := cls (lit "1")))
  exact ⟨first,macCongr derived (pairClassCong first (rfl (a := cls (lit "2"))))⟩

theorem sender {ex : Exe} (adm : T.IsAdmissibleTrace ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i σ} (fire : Execution.Fired T ex i R[3] σ)
    (own : ¬ Leaked ex (cls (v σ "pk_i"))) (peer : ¬ Leaked ex (cls (v σ "pk_r"))) :
    ∃ τ j, j < i ∧ Execution.Fired T ex j R[9] τ ∧ cls (v τ "pk_i") = cls (v σ "pk_i") ∧
      cls (v τ "pk_r") = cls (v σ "pk_r") ∧
      cls (R[9].actions[0].args[5].inst τ) = cls (R[3].actions[7].args[6].inst σ) ∧
      cls (R[9].actions[0].args[6].inst τ) = cls (R[3].actions[7].args[7].inst σ) := by
  obtain ⟨τ,j,lt,response,key,ad⟩ := certificate adm valid fire own peer
  obtain ⟨ep,he,π,u,_,start,leftState⟩ := fire.origin valid R[3].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[2],R[2].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ep,he,ρ,k,_,accepted,rightState⟩ := response.origin valid R[9].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[8],R[8].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have previous := (parts (hashPart (parts (hashPart ad)).1)).1
  have state : cls (R[2].conclusions[1].args[14].inst π) = cls (R[8].conclusions[0].args[13].inst ρ) :=
    (Option.some.inj (col leftState 14)).trans (previous.symm.trans (Option.some.inj (col rightState 13)).symm)
  obtain ⟨initiator,responder⟩ := identities adm valid accepted π (contextParts state).1
  have checkedPeer := checked adm valid accepted R[8].actions[6] (List.getElem_mem ..)
    R[8].actions[6].args[0] R[8].actions[6].args[1] (by decide +kernel) (by decide +kernel) rfl
  have rightPeer : cls (v ρ "pk_i") = cls (v τ "pk_i") := checkedPeer.trans (Option.some.inj (col rightState 3))
  refine ⟨τ,j,lt,response,(initiator.trans rightPeer).symm.trans (Option.some.inj (col leftState 2)),?_,?_⟩
  · exact (responder.trans (Option.some.inj (col rightState 2))).symm.trans (Option.some.inj (col leftState 3))
  · exact keyCongr (macParts key).1

end Wireguard.ResponseBinding
