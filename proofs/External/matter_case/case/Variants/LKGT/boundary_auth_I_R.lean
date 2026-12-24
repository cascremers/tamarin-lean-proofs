import External.matter_case.case.Variants.LKGT.HandshakeKeys
import External.matter_case.case.Variants.LKGT.Completion

namespace MatterCASE.boundary_auth_I_R
open Tamarin.Semantics Ephemeral FabricKeys SigningKeys Signatures EphemeralDH SigmaKeys

theorem proof : MatterCASE.boundary_auth_I_R := by
  intro tr adm θ _ initiator _ responder _ fid _ pi _ pr _ rand _ hash _ t seen
  obtain ⟨ex,valid,rfl⟩ := adm.1
  let data := pair pi (triple pr rand hash)
  obtain ⟨ep,he,σ,i,fire,rfl,same⟩ := Execution.fired_of_action valid
    (f := row "Commit_I" [cls initiator,cls responder,cls fid,cls data]) seen
  change ep ∈ [(R[10],R[10].actions[2])] at he
  obtain rfl := List.mem_singleton.mp he
  have id : cls (v σ "rNid") = cls responder := Option.some.inj (col same 1)
  have fab : cls (fresh σ "fid") = cls fid := Option.some.inj (col same 2)
  have args : cls (R[10].actions[2].args[3].inst σ) = cls data := Option.some.inj (col same 3)
  have own : cls (share (fresh σ "iEphsK")) = cls pi := (parts args).1
  have peer : cls (v σ "rEphpK") = cls pr := (parts (parts args).2).1
  rcases receivedI valid fire with ⟨τ,j,lt,sent,key⟩ | ⟨τ,j,lt,app,key⟩
  · left
    constructor
    · refine ⟨((j+1 : Nat) : Rat),?_,?_⟩
      · change ex.trace.actionOccursAt (row "Running_R_Sigma2" [cls responder,cls data]) _
        rw [← id,← args]
        exact HandshakeKeys.matchedI valid fire sent key
      · change ((j+1 : Nat) : Rat) < ((i+1 : Nat) : Rat)
        exact_mod_cast Nat.add_lt_add_right lt 1
    · rintro ⟨a,_,b,_,u,other,diff⟩
      obtain ⟨ep,he,ρ,k,next,rfl,eq⟩ := Execution.fired_of_action valid (f := row "Commit_I" [cls a,cls b,cls fid,cls data]) other
      change ep ∈ [(R[10],R[10].actions[2])] at he
      obtain rfl := List.mem_singleton.mp he
      have pk : cls (share (fresh ρ "iEphsK")) = cls pi := (parts (Option.some.inj (col eq 3))).1
      exact diff (congrArg (fun n : Nat => ((n+1 : Nat) : Rat)) (Completion.uniqueI valid next fire (pk.trans own.symm)))
  · right
    have fabric := SigmaShares.earlierLeak valid fire R[10].premises[3] (List.getElem_mem ..) rfl rfl rfl lt app
      (List.cons.inj (List.cons.inj key).2).1
    obtain ⟨l,leak,_⟩ := fabric
    refine ⟨⟨l,show ex.trace.actionOccursAt (row "Leak_IPK" [cls fid]) l from fab ▸ leak⟩,?_⟩
    rcases HandshakeKeys.publicI adm valid fire app (List.cons.inj key).1 with node | eph | eph
    · left
      change LeakBefore ex "Leak_NOsK" (cls responder) i
      exact id ▸ node
    · right; left
      change ∃ l, ex.trace.actionOccursAt (row "Leak_Eph" [cls pi]) l
      exact Classical.not_not.mp (show ¬ Clean ex (cls pi) from own ▸ eph)
    · right; right
      change ∃ l, ex.trace.actionOccursAt (row "Leak_Eph" [cls pr]) l
      exact Classical.not_not.mp (show ¬ Clean ex (cls pr) from peer ▸ eph)

#tamarin_check_axioms proof
end MatterCASE.boundary_auth_I_R
