import External.imessage_pq3.model.RatchetConnection

namespace iMessagePQ3.Auto_RootKeyConnectionReceive
open Tamarin.Semantics SessionIndex SessionEvents

theorem proof : iMessagePQ3.Auto_RootKeyConnectionReceive := by
  intro tr adm θ _ msg_id _ msg_i _ msg_me _ msg_them _ msg_m _ msg_ad _ msg_theirIdPk _ msg_myPk _ msg_theirPk _ msg_ecdhSS _ msg_myKemPk _ msg_maybeTheirKemPk _ msg_maybeNewKemPk _ msg_kemSS _ msg_encapPk _ msg_rk _ msg_ck _ msg_mk _ time_t ⟨message,symmetric,used⟩
  obtain ⟨ep,he,σ,fire,_⟩ := T.firing_of_action adm.1 symmetric
  change ep ∈ [(R[13],R[13].actions[4]),(R[15],R[15].actions[8])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · obtain ⟨p,hp,equal⟩ := List.mem_map.mp (fire.actionsAt message)
    have h : p.name = "MessageReceived" := congrArg Fact.name equal
    have impossible : p ∈ R[13].actions.filter (·.name == "MessageReceived") := List.mem_filter.mpr ⟨hp,beq_iff_eq.mpr h⟩
    change p ∈ [] at impossible
    contradiction
  · have messageEq := fire.identify_action "MessageReceived" rfl R[15].actions[6] (by rfl) message
    have keyEq := fire.identify_action "KeysUsed" rfl R[15].actions[9] (by rfl) used
    have fields := congrArg (fun f : GFact FV PV E => f.args) messageEq
    change [cls (σ ⟨"id",.fresh⟩),cls (.app "%+" [σ ⟨"i",.nat⟩, .app "%1" []]),cls (σ ⟨"Them",.pub⟩),cls (σ ⟨"Me",.pub⟩),cls (.app "sdec" [σ ⟨"ciphertext",.msg⟩, .app "hkdf" [σ ⟨"chainKey",.msg⟩, .pub "msg_key".toUTF8]]),cls (σ ⟨"AD",.pub⟩)] = [cls msg_id,cls msg_i,cls msg_them,cls msg_me,cls msg_m,cls msg_ad] at fields
    simp only [List.cons.injEq,and_true] at fields
    obtain ⟨idField,iField,themField,meField,mField,adField⟩ := fields
    have keyFields := congrArg (fun f : GFact FV PV E => f.args.take 10) keyEq
    change [cls (σ ⟨"theirIdPk",.msg⟩),cls (.app "exp" [.pub "g".toUTF8, σ ⟨"ecdhSk",.fresh⟩]),cls (σ ⟨"theirEcdhPk",.msg⟩),cls (.app "exp" [σ ⟨"theirEcdhPk",.msg⟩, σ ⟨"ecdhSk",.fresh⟩]),cls (.app "pqpk" [σ ⟨"kemSk",.fresh⟩]),cls (σ ⟨"maybeTheirKemPk",.msg⟩),cls (σ ⟨"maybeTheirNewKemPk",.msg⟩),cls (σ ⟨"kemSS",.msg⟩),cls (σ ⟨"encapPk",.msg⟩),cls (σ ⟨"rootKey",.msg⟩)] = [cls msg_theirIdPk,cls msg_myPk,cls msg_theirPk,cls msg_ecdhSS,cls msg_myKemPk,cls msg_maybeTheirKemPk,cls msg_maybeNewKemPk,cls msg_kemSS,cls msg_encapPk,cls msg_rk] at keyFields
    obtain ⟨v,hv,u,info,pk,dir,ut,sub⟩ := RatchetConnection.receiver fire
    rw [keyFields] at pk
    rw [idField,meField,themField] at info
    refine ⟨v,hv,u,info,pk,dir,ut,?_⟩
    obtain ⟨a,b,ha,hb,hsub⟩ := sub
    exact ⟨a,b,ha,⟨hb.1,(Msg.cls_eq_iff.mp iField).symm.trans hb.2.1,hb.2.2⟩,hsub⟩

#tamarin_check_axioms proof
end iMessagePQ3.Auto_RootKeyConnectionReceive
