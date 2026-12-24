import Distribution.examples.idbased.proofs.badIBSmodelingAttackSecrecy_BPIBS_4_simplified.Theory
import Distribution.examples.idbased.Shared.IBSSimplifiedInitiatorAliveness

namespace BP_IBS_BPIBS_4_simplified__BPIBS_v15_simplified_4002
open Tamarin.Semantics SimplifiedIBS
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem alivenessInitiatorNoSignReveal_proof : alivenessInitiatorNoSignReveal := by
  intro tr adm θ ht a _ b _ k _ t commit
  obtain ⟨ex,ok,rfl⟩ := adm.1
  apply Classical.byContradiction
  intro denied
  have noUser (u : Rat) (ev : ex.trace.actionOccursAt (row (p := true) "Reveal" [cls true (lit "ID_SIGN"),cls true b]) u) : False := by
    apply denied
    exact .inl (.inr ⟨u,ev⟩)
  have noMaster (u : Rat) (ev : ex.trace.actionOccursAt (row (p := true) "Reveal" [cls true (lit "PKG"),cls true (lit "SIGN")]) u) : False := by
    apply denied
    exact .inr ⟨u,ev⟩
  have peer := peerAlive (p := true) (ex := ex) (a := a) (b := b) (k := k) ok adm θ ht commit noUser noMaster
  exact denied (.inl (.inl (.inl peer)))

end BP_IBS_BPIBS_4_simplified__BPIBS_v15_simplified_4002
