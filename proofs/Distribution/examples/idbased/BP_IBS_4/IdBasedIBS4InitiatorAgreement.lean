import Distribution.examples.idbased.BP_IBS_4.IdBasedIBS4Actions

namespace BP_IBS_4.Signature
open Tamarin.Semantics
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
noncomputable section

theorem matchI {ex : Exe} (valid : Valid ex) (adm : deep.IsAdmissibleTrace ex.trace)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig) {a b t : M} {u : Rat}
    (commit : Act ex "Commit" a b (body "Initiator" "Responder" t) u)
    (nu : NoUser ex (cls b)) (nm : NoMaster ex) :
    ∃ i σ j τ, Fire ex i R[8] σ ∧ Fire ex j R[7] τ ∧
      cls (V τ "Resp") = cls b ∧ cls (V τ "Ini") = cls a ∧
      cls (kI σ) = cls t ∧
      cls (share (F τ "b")) = cls (V σ "resp_share") ∧ cls (V τ "ini_share") = cls (V σ "ini_share") := by
  obtain ⟨ep,found,σ,i,f,_,seen⟩ := Execution.fired_of_action (T := deep) valid commit
  change ep ∈ [(R[8],R[8].actions[7]),(R[9],R[9].actions[3])] at found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl | rfl
  · have e : [cls (V σ "Ini"),cls (V σ "Resp"),cls (body "Initiator" "Responder" (kI σ))] =
        [cls a,cls b,cls (body "Initiator" "Responder" t)] := congrArg Fact.args seen
    simp only [List.cons.injEq,and_true] at e
    have checked := verified8 valid adm θ sorts f (e.2.1.symm ▸ nu) nm
    have resultKey := (fields (fields e.2.2).2).2
    rcases checked with ⟨j,τ,g,id,eq⟩ | ⟨j,τ,g,id,eq⟩
    · exact (rolesDistinct ((fields eq).1)).elim
    · have inner := (fields (fields eq).2)
      have rest := fields inner.2
      exact ⟨i,σ,j,τ,f,g,id.trans e.2.1,rest.2.trans e.1,resultKey,rest.1,inner.1⟩
  · have e : [cls (V σ "Resp"),cls (V σ "Ini"),cls (body "Responder" "Initiator" (V σ "key"))] =
        [cls a,cls b,cls (body "Initiator" "Responder" t)] := congrArg Fact.args seen
    simp only [List.cons.injEq,and_true] at e
    exact (rolesDistinct ((fields e.2.2).1.symm)).elim

theorem weakI {ex : Exe} (valid : Valid ex) (adm : deep.IsAdmissibleTrace ex.trace)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig) {a b t : M} {u : Rat}
    (commit : Act ex "Commit" a b (body "Initiator" "Responder" t) u)
    (nu : NoUser ex (cls b)) (nm : NoMaster ex) :
    ∃ v, Msg.Built deep.sig v ∧ ∃ time, Act ex "Running" b a (body "Responder" "Initiator" v) time := by
  obtain ⟨_,_,j,τ,_,g,hb,ha,_⟩ := matchI valid adm θ sorts commit nu nm
  have running := (g.firingAt valid).action R[7].actions[6] (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail))
  change Act ex "Running" (V τ "Resp") (V τ "Ini") (body "Responder" "Initiator" (kR τ)) (timeOf j) at running
  unfold Act at running ⊢
  rw [ha,hb] at running
  exact ⟨kR τ, deep.built_term (by intro h; contradiction) g.sorted
    (.app "KDF" [.app "em" (pairingArgs (.app "pmult" [.var ⟨"b",.fresh⟩,.var ⟨"Auth_pk",.msg⟩]) (.var ⟨"ini_share",.msg⟩))]) (by decide +kernel),_,running⟩


end
end BP_IBS_4.Signature
