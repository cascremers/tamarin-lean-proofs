import External.matter_case_accurate_clock.case.DHNetwork

namespace MatterCASE.forward_secrecy_SS_R
open Tamarin.Semantics Ephemeral FabricKeys SigningKeys Signatures EphemeralDH DHObservation

theorem proof : MatterCASE.forward_secrecy_SS_R := by
  rintro tr adm θ _ first _ second _ fid _ pi _ pr _ secret _ t ⟨seen,noOp,noI,noR⟩ ⟨u,known⟩
  obtain ⟨ex,valid,rfl⟩ := adm.1
  obtain ⟨ep,he,σ,i,fire,rfl,same⟩ := Execution.fired_of_action valid
    (f := row "SS_R" [cls first,cls second,cls fid,cls pi,cls pr,cls secret]) seen
  change ep ∈ [(R[10],R[10].actions[3])] at he
  obtain rfl := List.mem_singleton.mp he
  have node : cls (v σ "iNid") = cls second := Option.some.inj (col same 1)
  have own : cls (share (fresh σ "rEphsK")) = cls pr := Option.some.inj (col same 4)
  have peer : cls (v σ "iEphpK") = cls pi := Option.some.inj (col same 3)
  change ¬ LeakBefore ex "Leak_NOsK" (cls second) i at noOp
  change Clean ex (cls pi) at noI
  change Clean ex (cls pr) at noR
  have honest : ¬ LeakBefore ex "Leak_NOsK" (cls (v σ "iNid")) i := by
    rintro ⟨l,leak,lt⟩
    exact noOp ⟨l,node ▸ leak,lt⟩
  have dh := shared (PeerCertificates.localR valid fire)
    (AuthenticatedShares.responder adm valid fire honest)
    (fun h => noR (own ▸ h)) (fun h => noI (peer ▸ h))
  have key : Protected ex (R[10].actions[3].args[5].inst σ) := dh
  have field : cls (R[10].actions[3].args[5].inst σ) = cls secret := Option.some.inj (col same 5)
  unfold Protected at key
  rw [field] at key
  exact Bool.noConfusion (key.symm.trans ((DHNetwork.network valid (x := cls secret) known []).2))

#tamarin_check_axioms proof
end MatterCASE.forward_secrecy_SS_R
