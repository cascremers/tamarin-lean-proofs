import External.imessage_pq3.model.PacketAgreement
import TamarinDyLean.ProtocolProofs.ExecutionAgreement
import TamarinDyLean.ProtocolProofs.FreshDetermines
import TamarinDyLean.ProtocolProofs.GeneratorExponent

namespace iMessagePQ3.GeneratedShare
open Tamarin.Semantics GroundExecution SessionIndex SignatureViews
open SessionEvents (T R Q row)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem generation {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {t id a b share}
    (gen : ex.trace.actionOccursAt (row "ECDHKeyGen" [id,a,b,share]) t) :
    ∃ r σ i, Execution.Fired T ex i r σ ∧ t = ((i+1 : Nat) : Rat) ∧
      cls (.app "exp" [lit "g",fr σ "ecdhSk"]) = share ∧
      row "Fr" [cls (fr σ "ecdhSk")] ∈ (r.inst E σ).premises := by
  obtain ⟨ep,he,σ,i,fire,time,eq⟩ := Execution.fired_of_action valid gen
  change ep ∈ [(R[12],R[12].actions[10]),(R[18],R[18].actions[8]),(R[19],R[19].actions[8])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl
  all_goals
    refine ⟨_,σ,i,fire,time,Option.some.inj (field eq 3),?_⟩
    exact List.mem_map.mpr ⟨⟨"Fr",false,[.var ⟨"ecdhSk",.fresh⟩]⟩,by decide +kernel,rfl⟩

/-- An ephemeral ECDH public share identifies the session that allocated
its exponent. Long-lived registration prekeys use a different action. -/
theorem session {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {t u id id' a b c d share}
    (gen : ex.trace.actionOccursAt (row "ECDHKeyGen" [id,a,b,share]) t)
    (other : ex.trace.actionOccursAt (row "ECDHKeyGen" [id',c,d,share]) u) : id = id' := by
  obtain ⟨r,σ,i,fire,ti,pk,fr1⟩ := generation valid gen
  obtain ⟨s,τ,j,prev,uj,pk',fr2⟩ := generation valid other
  have built {ρ : GSubst FV PV} (sorted : ρ.RespectsSorts T.sig) : (fr ρ "ecdhSk").Built T.sig :=
    T.built_term AuthenticatedPacket.ok.natsyms sorted (.var ⟨"ecdhSk",.fresh⟩) (by decide)
  have exp := TamarinDyLean.public_generator_injective AuthenticatedPacket.ok (by decide) (by decide)
    "g".toUTF8 (built fire.sorted) (built prev.sorted) (pk.trans pk'.symm)
  obtain rfl := fire.sameAllocationTime prev valid (by decide +kernel) exp fr1 fr2
  have eq := Theory.sameTimeAction (T := T) ⟨ex,valid,rfl⟩ "ECDHKeyGen" (by decide +kernel)
    rfl rfl gen (uj.trans ti.symm ▸ other)
  exact Option.some.inj (field eq 0)

end iMessagePQ3.GeneratedShare
