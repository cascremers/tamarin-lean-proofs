import Distribution.examples.idbased.badIBSmodeling_BPIBS_4_simplified.Theory
import Distribution.examples.idbased.Shared.IBSSimplifiedInitiatorAliveness

namespace BP_IBS_BPIBS_4
open Tamarin.Semantics SimplifiedIBS
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem alivenessInitiatorNoSignReveal_proof : alivenessInitiatorNoSignReveal := by
  intro tr adm θ ht a _ b _ k _ t commit
  obtain ⟨ex,ok,rfl⟩ := adm.1
  apply Classical.byContradiction
  intro denied
  have noUser (u : Rat) (ev : ex.trace.actionOccursAt (row (p := false) "Reveal" [cls false (lit "ID_SIGN"),cls false b]) u) : False := by
    apply denied
    exact .inr (.inr (.inl ⟨u,ev⟩))
  have noMaster (u : Rat) (ev : ex.trace.actionOccursAt (row (p := false) "Reveal" [cls false (lit "PKG"),cls false (lit "SIGN")]) u) : False := by
    apply denied
    exact .inr (.inr (.inr ⟨u,ev⟩))
  have peer := peerAlive (p := false) (ex := ex) (a := a) (b := b) (k := k) ok adm θ ht commit noUser noMaster
  exact denied (.inl peer)

end BP_IBS_BPIBS_4
