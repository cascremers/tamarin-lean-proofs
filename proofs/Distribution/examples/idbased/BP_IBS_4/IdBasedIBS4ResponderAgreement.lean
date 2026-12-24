import Distribution.examples.idbased.BP_IBS_4.IdBasedIBS4ResponseShare
import Distribution.examples.idbased.BP_IBS_4.IdBasedIBS4SessionAgreement

namespace BP_IBS_4.Signature
open Tamarin.Semantics Exposure
set_option maxHeartbeats 6000000
noncomputable section

theorem agreedR {ex : Exe} (valid : Valid ex) (adm : deep.IsAdmissibleTrace ex.trace)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig) {a b t : M} {u : Rat}
    (commit : Act ex "Commit" a b (body "Responder" "Initiator" t) u)
    (na : NoUser ex (cls a)) (nb : NoUser ex (cls b)) (nm : NoMaster ex) :
    ∃ j, Act ex "Running" b a (body "Initiator" "Responder" t) j := by
  obtain ⟨i,σ,j,τ,finish,init,hb,ha,hk,reply⟩ := matchR valid adm θ sorts commit nb nm
  obtain ⟨ep,found,ρ,k,_,resp,stateEq⟩ := finish.origin valid R[9].premises[0] (.head _)
  change ep ∈ [(R[7],R[7].conclusions[1])] at found
  obtain rfl := List.mem_singleton.mp found
  have args := congrArg Fact.args stateEq
  change [_,_,_,_,_,_,cls (share (F ρ "b")),_,_,cls (kR ρ)] = [_,_,_,_,_,_,cls (V σ "resp_share"),_,_,cls (V σ "key")] at args
  simp only [List.cons.injEq,and_true] at args
  have signed := verified8 valid adm θ sorts init (ha.symm ▸ na) nm
  rcases signed with ⟨l,υ,other,id,sig⟩ | ⟨l,υ,other,id,sig⟩
  · exact (rolesDistinct ((fields sig).1)).elim
  have parts := fields (fields sig).2
  have shares := (fields parts.2).1
  obtain rfl := sameResponse valid other resp (shares.trans (reply.trans args.2.2.2.2.2.2.1.symm))
  have eq := other.same.symm.trans resp.same
  have act := congrArg (fun gr : GroundRuleInstance FV PV E => gr.actions[6]?.map Fact.args) eq
  change some [_,_,cls (body "Responder" "Initiator" (kR υ))] = some [_,_,cls (body "Responder" "Initiator" (kR ρ))] at act
  have bk := congrArg (fun l : List C => l[2]?) (Option.some.inj act)
  have keyEq := (fields (fields (Option.some.inj bk)).2).2
  have matching := keysMatch valid adm θ sorts init other shares parts.1
  have ours := matching.symm.trans (keyEq.trans (args.2.2.2.2.2.2.2.2.2.trans hk))
  have seen := (init.firingAt valid).action R[8].actions[6] (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail))
  change Act ex "Running" (V τ "Ini") (V τ "Resp") (body "Initiator" "Responder" (kI τ)) (timeOf j) at seen
  have bodyEq : cls (body "Initiator" "Responder" (kI τ)) = cls (body "Initiator" "Responder" t) := by
    unfold body pair
    simp only [← binaryClass,ours]
  unfold Act at seen ⊢
  rw [ha,hb,bodyEq] at seen
  exact ⟨_,seen⟩

end
end BP_IBS_4.Signature
