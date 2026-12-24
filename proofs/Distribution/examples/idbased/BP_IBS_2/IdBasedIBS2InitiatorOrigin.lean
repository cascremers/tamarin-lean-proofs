import Distribution.examples.idbased.BP_IBS_2.IdBasedIBS2Origin

namespace BP_IBS_2.Signature
open Tamarin.Semantics
noncomputable section

theorem participantI {ex : Exe} (valid : Valid ex) (adm : deep.IsAdmissibleTrace ex.trace)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig) {a b k : M} {t : Rat}
    (commit : Act ex "Commit" a b (body "Initiator" "Responder" k) t)
    (nu : NoUser ex (cls b)) (nm : NoMaster ex) :
    ∃ peer, Msg.Built deep.sig peer ∧ ∃ v, Msg.Built deep.sig v ∧
      ∃ j, Act ex "Running" b peer (body "Responder" "Initiator" v) j := by
  obtain ⟨ep,found,σ,i,f,_,seen⟩ := Execution.fired_of_action (T := deep) valid commit
  change ep ∈ [(R[8],R[8].actions[7]),(R[9],R[9].actions[3])] at found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl | rfl
  · have id : cls (V σ "Resp") = cls b := Option.some.inj (congrArg (fun p : GFact FV PV E => p.args[1]?) seen)
    have signed := verified8 valid adm θ sorts f (id.symm ▸ nu) nm
    rcases signed with ⟨j,τ,g,signer,payload⟩ | ⟨j,τ,g,signer,payload⟩
    · exact (rolesDistinct (fields payload).1).elim
    · have action := (g.firingAt valid).action R[7].actions[6] (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail))
      change Act ex "Running" (V τ "Resp") (V τ "Ini") (body "Responder" "Initiator" (kR τ)) (timeOf j) at action
      unfold Act at action ⊢
      rw [signer.trans id] at action
      exact ⟨V τ "Ini",g.sorted ⟨"Ini",.msg⟩,kR τ,deep.built_term (by intro h; contradiction) g.sorted
        (.app "KDF" [.app "em" (pairingArgs (.app "pmult" [.var ⟨"b",.fresh⟩,.var ⟨"Auth_pk",.msg⟩]) (.var ⟨"ini_share",.msg⟩))])
        (by decide +kernel),_,action⟩
  · have eq := Option.some.inj (congrArg (fun p : GFact FV PV E => p.args[2]?) seen)
    exact (rolesDistinct (fields eq).1.symm).elim

end
end BP_IBS_2.Signature
