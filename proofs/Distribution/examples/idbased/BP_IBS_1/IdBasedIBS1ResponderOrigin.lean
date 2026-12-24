import Distribution.examples.idbased.BP_IBS_1.IdBasedIBS1Origin

namespace BP_IBS_1.Signature
open Tamarin.Semantics
noncomputable section

/-- Aliveness only requires a run by the signer. Its chosen peer and session
key are witnesses of the existential quantifiers in this statement. -/
theorem participantR {ex : Exe} (valid : Valid ex) (adm : deep.IsAdmissibleTrace ex.trace)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig) {a b k : M} {t : Rat}
    (commit : Act ex "Commit" a b (body "Responder" "Initiator" k) t)
    (nu : NoUser ex (cls b)) (nm : NoMaster ex) :
    ∃ peer, Msg.Built deep.sig peer ∧ ∃ v, Msg.Built deep.sig v ∧
      ∃ j, Act ex "Running" b peer (body "Initiator" "Responder" v) j := by
  obtain ⟨ep,found,σ,i,f,_,seen⟩ := Execution.fired_of_action (T := deep) valid commit
  change ep ∈ [(R[8],(R[8].actions.getLast? ).getD ⟨"",false,[]⟩),(R[9],R[9].actions[3])] at found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl | rfl
  · have eq := Option.some.inj (congrArg (fun p : GFact FV PV E => p.args[2]?) seen)
    exact (rolesDistinct (fields eq).1).elim
  · have id : cls (V σ "Ini") = cls b := Option.some.inj (congrArg (fun p : GFact FV PV E => p.args[1]?) seen)
    have signed := verified9 valid adm θ sorts f (id.symm ▸ nu) nm
    rcases signed with ⟨j,τ,g,signer,payload⟩ | ⟨j,τ,g,signer,payload⟩
    · have action := (g.firingAt valid).action ((R[8].actions.find? (·.name == "Running")).getD ⟨"",false,[]⟩) (by
        repeat (first | exact List.Mem.head _ | apply List.Mem.tail))
      change Act ex "Running" (V τ "Ini") (V τ "Resp") (body "Initiator" "Responder" (kI τ)) (timeOf j) at action
      unfold Act at action ⊢
      rw [signer.trans id] at action
      exact ⟨V τ "Resp",g.sorted ⟨"Resp",.msg⟩,kI τ,deep.built_term (by intro h; contradiction) g.sorted
        (.app "KDF" [.app "em" (pairingArgs (.app "pmult" [.var ⟨"a",.fresh⟩,.var ⟨"Auth_pk",.msg⟩]) (.var ⟨"resp_share",.msg⟩))])
        (by decide +kernel),_,action⟩
    · obtain ⟨ep,found,ρ,k,_,_,stateEq⟩ := f.origin valid R[9].premises[0] (.head _)
      change ep ∈ [(R[7],R[7].conclusions[1])] at found
      obtain rfl := List.mem_singleton.mp found
      have reply : cls (share (F ρ "b")) = cls (V σ "resp_share") :=
        Option.some.inj (congrArg (fun p : GFact FV PV E => p.args[6]?) stateEq)
      have same := payload.trans reply.symm
      let w : Target := ⟨cls (lit ""),cls (lit ""),fun _ => false⟩
      have bad : false = true := congrArg (hint w) same
      contradiction

end
end BP_IBS_1.Signature
