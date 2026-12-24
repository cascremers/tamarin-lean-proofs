import External.oauth_wim.OAuth_proof.redir_loops_beginning
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OAuth.redir_loops_beginning` of `corpus-large/oauth-wim/OAuth_proof.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.oauth_wim.OAuth_proof.redir_loops_beginning.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OAuth.deep _root_.OAuth.redir_loops_beginning.deep :=
  OAuth.redir_loops_beginning.proof
#semantics_holds_axioms TamarinProofs.Large.oauth_wim.OAuth_proof.redir_loops_beginning.holds via OAuth.redir_loops_beginning.proof
