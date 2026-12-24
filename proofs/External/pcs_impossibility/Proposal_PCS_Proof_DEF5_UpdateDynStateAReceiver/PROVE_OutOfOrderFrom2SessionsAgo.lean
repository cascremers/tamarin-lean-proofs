import External.pcs_impossibility.Proposal_PCS_Proof_DEF5_UpdateDynStateAReceiver.Theory
import TamarinDyLean.ProtocolProofs.ActionArguments
import TamarinDyLean.ProtocolProofs.FreshDetermines
import TamarinDyLean.Replay.Kernel
import TamarinDyLean.ProtocolProofs.GroundBindings

namespace Proposal
open Tamarin.Semantics CausalPredecessor

theorem PROVE_OutOfOrderFrom2SessionsAgo.refutation : ¬ PROVE_OutOfOrderFrom2SessionsAgo := by
  rintro ⟨tr,adm,holds⟩
  let b : GroundExecution.GroundBindings Proposal.deep.sig := {}
  let θ : Valuation FV PV := ⟨b.subst, fun _ => 0⟩
  obtain ⟨s1, hs1, s2, hs2, s3, hs3, ua, hua, da, hda, ub, hub, db, hdb, r1, hr1, r2, hr2, r3, hr3, r4, hr4, r5, hr5, i, j, k, l, seen⟩ := holds θ b.sorted
  have law := adm.2 Proposal.OutOfOrderA.deep
    (List.getElem_mem (l := Proposal.deep.restrictions) (n := 16) (by decide))
  exact law θ b.sorted s1 hs1 s2 hs2 s3 hs3 ua hua da hda ub hub db hdb r1 hr1 r2 hr2 r3 hr3 r4 hr4 r5 hr5 i j k l seen

#tamarin_check_axioms PROVE_OutOfOrderFrom2SessionsAgo.refutation
end Proposal
