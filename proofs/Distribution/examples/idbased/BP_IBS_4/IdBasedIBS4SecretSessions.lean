import Distribution.examples.idbased.BP_IBS_4.IdBasedIBS4SecrecyDegree
import Distribution.examples.idbased.BP_IBS_4.IdBasedIBS4ResponseShare

namespace BP_IBS_4.Signature.Secrecy
open Tamarin.Semantics
noncomputable section

def HonestKey (ex : Exe) (k : C) :=
  ∃ i σ j τ, Fire ex i R[8] σ ∧ Fire ex j R[7] τ ∧
    cls (share (F τ "b")) = cls (V σ "resp_share") ∧ cls (V τ "ini_share") = cls (V σ "ini_share") ∧
    (cls (kI σ) = k ∨ cls (kR τ) = k)

theorem signedReply {ex : Exe} (valid : Valid ex) (adm : deep.IsAdmissibleTrace ex.trace)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig) {i σ} (f : Fire ex i R[8] σ)
    (nu : NoUser ex (cls (V σ "Resp"))) (nm : NoMaster ex) :
    ∃ j τ, Fire ex j R[7] τ ∧ cls (share (F τ "b")) = cls (V σ "resp_share") ∧
      cls (V τ "ini_share") = cls (V σ "ini_share") := by
  rcases verified8 valid adm θ sorts f nu nm with ⟨j,τ,g,_,payload⟩ | ⟨j,τ,g,_,payload⟩
  · exact (rolesDistinct (fields payload).1).elim
  · have inside := fields (fields payload).2
    exact ⟨j,τ,g,by first | exact (fields inside.2).1 | exact inside.2,inside.1⟩

theorem honestI {ex : Exe} (valid : Valid ex) (adm : deep.IsAdmissibleTrace ex.trace)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig) {i σ} (f : Fire ex i R[8] σ)
    (nu : NoUser ex (cls (V σ "Resp"))) (nm : NoMaster ex) : HonestKey ex (cls (kI σ)) := by
  obtain ⟨j,τ,g,reply,offer⟩ := signedReply valid adm θ sorts f nu nm
  exact ⟨i,σ,j,τ,f,g,reply,offer,Or.inl rfl⟩

theorem honestR {ex : Exe} (valid : Valid ex) (adm : deep.IsAdmissibleTrace ex.trace)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig) {i σ} (f : Fire ex i R[9] σ)
    (nu : NoUser ex (cls (V σ "Ini"))) (nm : NoMaster ex)
    (cleanPeer : ∀ {l υ}, Fire ex l R[8] υ →
      cls (smI (V υ "resp_share") (V υ "Resp")) = cls (smI (V σ "resp_share") (V σ "Resp")) →
      NoUser ex (cls (V υ "Resp"))) : HonestKey ex (cls (V σ "key")) := by
  obtain ⟨ep,found,ρ,k,_,resp,stateEq⟩ := f.origin valid R[9].premises[0] (.head _)
  change ep ∈ [(R[7],R[7].conclusions[1])] at found
  obtain rfl := List.mem_singleton.mp found
  have respShare : cls (share (F ρ "b")) = cls (V σ "resp_share") :=
    Option.some.inj (congrArg (fun p : GFact FV PV E => p.args[6]?) stateEq)
  have key : cls (kR ρ) = cls (V σ "key") := Option.some.inj (congrArg (fun p : GFact FV PV E => p.args[9]?) stateEq)
  rcases verified9 valid adm θ sorts f nu nm with ⟨l,υ,init,_,payload⟩ | ⟨l,υ,_,_,payload⟩
  · have echo : cls (V υ "resp_share") = cls (V σ "resp_share") := by
      first | exact (fields (fields payload).2).1 | exact (fields payload).2
    obtain ⟨j,τ,g,reply,offer⟩ := signedReply valid adm θ sorts init (cleanPeer init payload) nm
    obtain rfl := sameResponse valid g resp (reply.trans (echo.trans respShare.symm))
    have same := g.same.symm.trans resp.same
    have act := congrArg (fun gr : GroundRuleInstance FV PV E => gr.actions[6]?.map Fact.args) same
    change some [_,_,cls (body "Responder" "Initiator" (kR τ))] = some [_,_,cls (body "Responder" "Initiator" (kR ρ))] at act
    have bk := congrArg (fun args : List C => args[2]?) (Option.some.inj act)
    have eq := (fields (fields (Option.some.inj bk)).2).2
    exact ⟨l,υ,j,τ,init,g,reply,offer,Or.inr (eq.trans key)⟩
  · exact (rolesDistinct (fields payload).1.symm).elim

theorem negativeIndex {ex : Exe} (valid : Valid ex) (noAuthority : NoAuthority ex)
    {k : C} (honest : HonestKey ex k) : has ex k (-1) := by
  obtain ⟨i,σ,j,τ,init,resp,reply,offer,key⟩ := honest
  have a := init.premise_invariant valid (tracked ex) (trackedStep valid noAuthority) R[8].premises[0] (.head _)
  have b := resp.premise_invariant valid (tracked ex) (trackedStep valid noAuthority) R[7].premises[0] (.head _)
  change has ex (cls (V σ "Auth_pk")) 0 ∧ has ex (cls (V σ "ini_share")) 0 ∧ weight ex (cls (F σ "a")) = -1 at a
  change _ ∧ has ex (cls (V τ "Auth_pk")) 0 ∧ _ at b
  have fb : weight ex (cls (F τ "b")) = -1 := freshWeight valid resp "b" (.tail _ (.head _))
  rcases key with rfl | rfl
  · exact hiddenKey a.2.2 a.1 (reply ▸ shareHas fb)
  · exact hiddenKey fb b.2.1 (offer.symm ▸ a.2.1)

theorem labelsDiffer : cls (lit "R") ≠ cls (lit "KEY") := by
  let w : Target := ⟨cls (lit ""),cls (lit ""),fun _ => false⟩
  intro eq
  have bad : false = true := congrArg (hint w) eq
  contradiction

theorem honestSecret {ex : Exe} (valid : Valid ex) (adm : deep.IsAdmissibleTrace ex.trace)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig) {a k : M} {t : Rat}
    (secret : ex.trace.actionOccursAt ⟨"Secret",false,[cls (lit "KEY"),cls a,cls k]⟩ t)
    (nu : ∀ id, Msg.Built deep.sig id → NoUser ex (cls id)) (nm : NoMaster ex) : HonestKey ex (cls k) := by
  obtain ⟨ep,found,σ,i,f,_,seen⟩ := Execution.fired_of_action (T := deep) valid secret
  change ep ∈ [(R[6],R[6].actions[1]),(R[7],R[7].actions[5]),(R[8],R[8].actions[4]),(R[9],R[9].actions[1])] at found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl | rfl | rfl | rfl
  · exact (labelsDiffer (List.cons.inj (congrArg Fact.args seen)).1).elim
  · exact (labelsDiffer (List.cons.inj (congrArg Fact.args seen)).1).elim
  · have key : cls (kI σ) = cls k := Option.some.inj (congrArg (fun q : GFact FV PV E => q.args[2]?) seen)
    exact key ▸ honestI valid adm θ sorts f (nu _ (f.sorted ⟨"Resp",.msg⟩)) nm
  · have key : cls (V σ "key") = cls k := Option.some.inj (congrArg (fun q : GFact FV PV E => q.args[2]?) seen)
    exact key ▸ honestR valid adm θ sorts f (nu _ (f.sorted ⟨"Ini",.msg⟩)) nm (fun g _ => nu _ (g.sorted ⟨"Resp",.msg⟩))

end
end BP_IBS_4.Signature.Secrecy
