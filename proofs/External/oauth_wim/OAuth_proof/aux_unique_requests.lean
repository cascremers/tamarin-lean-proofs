import External.oauth_wim.OAuth_proof.Theory
import TamarinDyLean.ProtocolProofs.IndexedBudget
import TamarinDyLean.Replay.Kernel

namespace OAuth.aux_unique_requests
open Tamarin.Semantics
private abbrev T := OAuth.deep
private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) T.sig.equations

theorem proof : OAuth.aux_unique_requests := by
  intro tr adm θ _ msg_nonce _ time_i time_j ⟨first,second⟩
  exact IndexedBudget.uniqueTime (T := T) [("Browser_Out",6), ("Browser_Send_HTTP_Post_Ref",15), ("Browser_Send_HTTP",16), ("Send_Request",3)] [("Send_Request_Nonce",0)]
    (by decide +kernel) (by decide +kernel) adm.1 (cls msg_nonce) rfl rfl first second

#tamarin_check_axioms proof
end OAuth.aux_unique_requests
