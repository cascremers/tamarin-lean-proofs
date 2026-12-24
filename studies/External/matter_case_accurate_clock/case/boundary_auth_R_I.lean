import External.matter_case_accurate_clock.case.ResponderTranscript
import External.matter_case_accurate_clock.case.Completion

namespace MatterCASE.boundary_auth_R_I
open Tamarin.Semantics Ephemeral FabricKeys SigningKeys Signatures EphemeralDH

theorem proof : MatterCASE.boundary_auth_R_I := by
  intro tr adm θ _ responder _ initiator _ fid _ pi _ pr _ secret _ t seen
  obtain ⟨ex,valid,rfl⟩ := adm.1
  obtain ⟨ep,he,σ,i,fire,rfl,same⟩ := Execution.fired_of_action valid
    (f := row "Commit_R" [cls responder,cls initiator,cls fid,cls pi,cls pr,cls secret]) seen
  change ep ∈ [(R[10],R[10].actions[2])] at he
  obtain rfl := List.mem_singleton.mp he
  have id : cls (v σ "iNid") = cls initiator := Option.some.inj (col same 1)
  have fab : cls (fresh σ "fid") = cls fid := Option.some.inj (col same 2)
  have own : cls (share (fresh σ "rEphsK")) = cls pr := Option.some.inj (col same 4)
  have peer : cls (v σ "iEphpK") = cls pi := Option.some.inj (col same 3)
  rcases SigmaCipher.receivedR valid fire with ⟨τ,j,lt,sent,key⟩ | ⟨τ,j,lt,app,key⟩
  · left
    constructor
    · refine ⟨((j+1 : Nat) : Rat),?_,?_⟩
      · have fields := ResponderTranscript.matched valid fire sent key
        rw [same] at fields
        have eq : R[9].actions[3].inst E τ = row "Running_I" [cls initiator,cls responder,cls fid,cls pi,cls pr,cls secret] :=
          congrArg (row "Running_I") fields
        change ex.trace.actionOccursAt (row "Running_I" [cls initiator,cls responder,cls fid,cls pi,cls pr,cls secret]) _
        rw [← eq]
        exact (sent.firingAt valid).action R[9].actions[3] (List.getElem_mem ..)
      · change ((j+1 : Nat) : Rat) < ((i+1 : Nat) : Rat)
        exact_mod_cast Nat.add_lt_add_right lt 1
    · rintro ⟨a,_,b,_,u,other,diff⟩
      obtain ⟨ep,he,ρ,k,next,rfl,eq⟩ := Execution.fired_of_action valid
        (f := row "Commit_R" [cls a,cls b,cls fid,cls pi,cls pr,cls secret]) other
      change ep ∈ [(R[10],R[10].actions[2])] at he
      obtain rfl := List.mem_singleton.mp he
      have pk : cls (share (fresh ρ "rEphsK")) = cls pr := Option.some.inj (col eq 4)
      exact diff (congrArg (fun n : Nat => ((n+1 : Nat) : Rat)) (Completion.uniqueR valid next fire (pk.trans own.symm)))
  · right
    let ss : M := .app "exp" [v σ "iEphpK",fresh σ "rEphsK"]
    let salt := pair (v σ "ipk") (SigmaShares.digest (pair (v σ "Msg1") (v σ "Msg2")))
    have ck : cls (v τ "x1") = cls (.app "kdf" [ss,salt,.pub "Sigma3".toUTF8]) := (List.cons.inj key).1
    obtain ⟨κ,k,before,derive,sharedKey,ipk⟩ := SessionKeyOrigin.fromPremise valid app rules[31].premises[0]
      (List.getElem_mem ..) (ss := ss) (salt := salt) (label := .pub "Sigma3".toUTF8)
      (by rw [← ck]; exact List.mem_singleton_self _)
    obtain ⟨l,leak,_⟩ := SigmaShares.earlierLeak valid fire R[10].premises[2] (List.getElem_mem ..)
      rfl rfl rfl (Nat.lt_trans before lt) derive ipk
    refine ⟨⟨l,show ex.trace.actionOccursAt (row "Leak_IPK" [cls fid]) l from fab ▸ leak⟩,?_⟩
    rcases HandshakeKeys.publicR adm valid fire derive sharedKey with node | eph | eph
    · left
      change LeakBefore ex "Leak_NOsK" (cls initiator) i
      exact id ▸ node
    · right; right
      change ∃ l, ex.trace.actionOccursAt (row "Leak_Eph" [cls pr]) l
      exact Classical.not_not.mp (show ¬ Clean ex (cls pr) from own ▸ eph)
    · right; left
      change ∃ l, ex.trace.actionOccursAt (row "Leak_Eph" [cls pi]) l
      exact Classical.not_not.mp (show ¬ Clean ex (cls pi) from peer ▸ eph)

#tamarin_check_axioms proof
end MatterCASE.boundary_auth_R_I
