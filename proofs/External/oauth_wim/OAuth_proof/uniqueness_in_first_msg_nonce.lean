import External.oauth_wim.OAuth_proof.Theory
import TamarinDyLean.ProtocolProofs.IndexedBudget
import TamarinDyLean.Replay.Kernel

namespace OAuth.uniqueness_in_first_msg_nonce
open Tamarin.Semantics
private abbrev T := OAuth.deep
private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) T.sig.equations

theorem proof : OAuth.uniqueness_in_first_msg_nonce := by
  intro tr adm θ _ msg_browser _ msg_dom _ msg_innonce _ msg_redirnonce _ msg_outnonce _ msg_body _ msg_domtwo _ msg_outnoncetwo _ msg_bodytwo _ msg_status _ msg_otherstatus _ time_i time_j ⟨first,second⟩
  exact IndexedBudget.uniqueTime (T := T) [("ProcessRedirectFinish",2), ("ProcessRedirectOrigin",2), ("ProcessRedirectFragment",2), ("ProcessRedirect",2), ("BrowserData",5), ("Browser_Out",6), ("Browser_Send_HTTP_Post_Ref",15), ("Browser_Send_HTTP",16), ("Send_Request",3)] [("Continue_Redir",2)]
    (by decide +kernel) (by decide +kernel) adm.1 (cls msg_innonce) rfl rfl first second

#tamarin_check_axioms proof
end OAuth.uniqueness_in_first_msg_nonce
