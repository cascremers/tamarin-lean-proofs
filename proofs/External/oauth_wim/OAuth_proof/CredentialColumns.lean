import External.oauth_wim.OAuth_proof.BrowserSecrets
import TamarinDyLean.ProtocolProofs.ExposureHistory

namespace OAuth.CredentialColumns
open Tamarin.Semantics GroundExecution Redirect CredentialRegistration Exposure AuthorizationResponse

/-- Columns that never expose the target login. HTTP body fields are handled
separately because an HTTPS POST to the authorization server may carry it. -/
def columns : Columns := [
  ("AdvScript",[2]), ("BrowserData",[7,9,10]), ("Browser_In",[5,6,7]), ("Browser_Out",[5,9,10,11,13,14]),
  ("Browser_Send_HTTP",[6,7,9,11]), ("Browser_Send_HTTP_Post_Ref",[6,7,9,11]), ("ClientCredentials",[2]),
  ("CookiesPlain",[3]), ("CookiesSec",[3]), ("Document",[3]), ("In",[0]), ("IncomingPlain",[2]), ("IncomingSec",[2]),
  ("K",[0]), ("LocalStorage",[4]), ("Out",[0]), ("ProcessRedirect",[11,12,13,18]),
  ("ProcessRedirectFinish",[6,11,12,13]), ("ProcessRedirectFragment",[11,12,17]), ("ProcessRedirectOrigin",[11,12,13]),
  ("ProcessingDocument",[6]), ("RedirectURL",[1]), ("Request",[6,7,8,10,11]), ("Response",[5,6,7,10]),
  ("Send_Reply",[5,6,7,10]), ("Send_Request",[6,7,8,10,11,12]), ("Send_Request_Browser",[6,7,9,11]),
  ("ServerSecret",[1]), ("Server_Out",[5,6,7,10]), ("SessionStorage",[5])]

def exceptions : List (String × Var) :=
  [(R[0].name,⟨"body",.msg⟩),(R[3].name,⟨"body",.msg⟩),(R[41].name,⟨"body",.msg⟩),
   (R[42].name,⟨"body",.msg⟩),(R[70].name,⟨"data",.msg⟩)]

def extra (r : Rule) (v : Var) := independent "Credentials" r v || exceptions.contains (r.name,v)

theorem checked : (T.protocolAndDeductionRules ++ [freshRule]).all (checkedUsing columns extra) = true := by
  decide +kernel

abbrev ok (tag : Nat) : (model tag).Respects E := Exposure.respects (by decide +kernel) tag
abbrev marks (tag : Nat) := (model tag).onClass (ok tag)
abbrev Past (tag : Nat) (tr : Tr) (t : Rat) := EarlierSafe (T := T) (ok tag) columns tr t

structure Protected (tr : Tr) where
  browser : C
  domain : V
  tag : Nat
  registration : Registered tr browser (cls domain) (cls (.fresh tag))
  browserClean : ¬ compromised tr browser
  domainClean : ¬ compromisedDomain tr (cls domain)

theorem Protected.owner {tr : Tr} (c : Protected tr) (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {b d login} (registration : Registered tr b d login) (marked : marks c.tag login ≠ clear) :
    b = c.browser ∧ d = cls c.domain := by
  obtain ⟨t,seen⟩ := registration
  obtain ⟨ep,he,σ,fire,event⟩ := T.firing_of_action valid seen
  change ep ∈ [(R[72],R[72].actions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨n,value⟩ := fire.sorted ⟨"login",.fresh⟩
  have eq : cls (fr σ "login") = login := Option.some.inj (col event 2)
  change fr σ "login" = .fresh n at value
  rw [value] at eq
  have same : n = c.tag := by
    apply Classical.byContradiction
    intro ne
    apply marked
    rw [← eq]
    funext path
    exact decide_eq_false ne
  have tagged : login = cls (.fresh c.tag) := eq.symm.trans (congrArg (fun k : Nat => cls (.fresh k)) same)
  exact CredentialRegistration.endpoints valid ⟨t,tagged ▸ seen⟩ c.registration

end OAuth.CredentialColumns
