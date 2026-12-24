import Distribution.examples.idbased.Shared.IdBasedIBS4Origin

namespace BP_IBS_4.Signature
open Tamarin.Semantics
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
noncomputable section

abbrev body (role peer : String) (key : M) := pair (lit role) (pair (lit peer) key)
abbrev timeOf (i : Nat) := ((i+1 : Nat) : Rat)
abbrev Act (ex : Exe) (name : String) (a b m : M) (t : Rat) :=
  ex.trace.actionOccursAt ⟨name,false,[cls a,cls b,cls m]⟩ t

abbrev key (ep pk other : M) : M := .app "KDF" [.app "em" (pairingArgs (.app "pmult" [ep,pk]) other)]
abbrev kI (σ : GS) := key (F σ "a") (V σ "Auth_pk") (V σ "resp_share")
abbrev kR (σ : GS) := key (F σ "b") (V σ "Auth_pk") (V σ "ini_share")


end
end BP_IBS_4.Signature
