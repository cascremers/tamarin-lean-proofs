import External.oauth_wim.OAuth_proof.Theory
import TamarinDyLean.ProtocolProofs.ActionArguments
import TamarinDyLean.Replay.Kernel

namespace OAuth
open Tamarin.Semantics CausalPredecessor

theorem aux_redirect_chain_ref.proof : aux_redirect_chain_ref := by
  intro tr admissible θ _ browser _ nonce _ body _ dom _ time_i event
  let cls (m : Msg FV PV) := m.cls OAuth.deep.sig.equations
  obtain ⟨prior, xs, built, ⟨occurred, same⟩, earlier⟩ :=
    priorArguments OAuth.deep ⟨"Fresh_Redirnonce_Ref", false, some [0, 1, 2]⟩ ⟨"Send_redirnonce_ref", false, some [0, 1, 2]⟩
      [⟨"BrowserData", false, some [0, 13, 10]⟩,
      ⟨"Browser_Out", false, some [0, 17, 13]⟩,
      ⟨"Browser_Send_HTTP", false, some [0, 15, 11]⟩,
      ⟨"Browser_Send_HTTP_Post_Ref", false, some [0, 14, 11]⟩,
      ⟨"ProcessRedirect", false, some [1, 19, 18]⟩,
      ⟨"ProcessRedirectFinish", false, some [1, 14, 13]⟩,
      ⟨"ProcessRedirectFragment", false, some [1, 18, 17]⟩,
      ⟨"ProcessRedirectOrigin", false, some [1, 14, 13]⟩] 6
      (by decide +kernel) (by decide +kernel)
      (by intro enabled; first | contradiction | intro n; exact ⟨rfl, rfl⟩)
      admissible.1 event (k := [cls browser, cls nonce, cls body]) rfl
  change some [cls (xs 0), cls (xs 1), cls (xs 2)] = some [cls browser, cls nonce, cls body] at same
  simp only [Option.some.injEq, List.cons.injEq, and_true] at same
  obtain ⟨h0, h1, h2⟩ := same
  change tr.actionOccursAt ⟨"Fresh_Redirnonce_Ref", false, [cls (xs 0), cls (xs 1), cls (xs 2), cls (xs 3), cls (xs 4), cls (xs 5)]⟩ prior at occurred
  rw [h0, h1, h2] at occurred
  exact ⟨xs 3, built 3, xs 4, built 4, xs 5, built 5, prior, occurred⟩

#tamarin_check_axioms aux_redirect_chain_ref.proof
end OAuth
