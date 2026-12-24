import External.ssi_reference.ss_theory.ReplaySetup
import TamarinDyLean.ProtocolProofs.ActionOrigin
import TamarinDyLean.ProtocolProofs.QuotientApplication

namespace Reference_SSI
open Tamarin.Semantics

theorem helper_issued_credential_has_standard_shape.proof : helper_issued_credential_has_standard_shape := by
  intro tr admissible θ _ iid _ i _ h _ ctype _ securedCredential _ time_issued event
  obtain ⟨frame, origin, σ, sorted, eqn, together⟩ := Theory.action_frame admissible.1 event
  change frame ∈ [(Reference_SSI.deep.rules[13].actions[2], Reference_SSI.deep.rules[13].actions)] at origin
  simp only [List.mem_cons, List.not_mem_nil, or_false] at origin
  rcases origin with rfl
  · have hargs := congrArg Fact.args eqn
    change [Msg.cls Reference_SSI.deep.sig.equations (σ ⟨"iid", .msg⟩), Msg.cls Reference_SSI.deep.sig.equations (σ ⟨"i", .msg⟩), Msg.cls Reference_SSI.deep.sig.equations (σ ⟨"h", .msg⟩), Msg.cls Reference_SSI.deep.sig.equations (σ ⟨"ctype", .msg⟩), Msg.cls Reference_SSI.deep.sig.equations (.app "scred" [(.app "cred" [(σ ⟨"i", .msg⟩), (σ ⟨"h", .msg⟩), (σ ⟨"ctype", .msg⟩), (σ ⟨"pdata", .msg⟩), (σ ⟨"meta", .fresh⟩)]), (.app "sign" [(.app "cred" [(σ ⟨"i", .msg⟩), (σ ⟨"h", .msg⟩), (σ ⟨"ctype", .msg⟩), (σ ⟨"pdata", .msg⟩), (σ ⟨"meta", .fresh⟩)]), (σ ⟨"skI", .msg⟩)])])] = [Msg.cls Reference_SSI.deep.sig.equations iid, Msg.cls Reference_SSI.deep.sig.equations i, Msg.cls Reference_SSI.deep.sig.equations h, Msg.cls Reference_SSI.deep.sig.equations ctype, Msg.cls Reference_SSI.deep.sig.equations securedCredential] at hargs
    simp only [List.cons.injEq, and_true] at hargs
    obtain ⟨h0, h1, h2, h3, h4⟩ := hargs
    simp only [Msg.cls_app, List.map_cons, List.map_nil] at h4
    refine ⟨(σ ⟨"pdata", .msg⟩), (Term.inst_built (sig := Reference_SSI.deep.sig) (by intro h; contradiction) sorted (.var ⟨"pdata", .msg⟩) (by decide)), (σ ⟨"meta", .fresh⟩), (Term.inst_built (sig := Reference_SSI.deep.sig) (by intro h; contradiction) sorted (.var ⟨"meta", .fresh⟩) (by decide)), (σ ⟨"skI", .msg⟩), (Term.inst_built (sig := Reference_SSI.deep.sig) (by intro h; contradiction) sorted (.var ⟨"skI", .msg⟩) (by decide)), ?_, ?_⟩
    · apply Msg.cls_eq_iff.mp
      change Msg.cls Reference_SSI.deep.sig.equations securedCredential = Msg.cls Reference_SSI.deep.sig.equations (.app "scred" [(.app "cred" [i, h, ctype, (σ ⟨"pdata", .msg⟩), (σ ⟨"meta", .fresh⟩)]), (.app "sign" [(.app "cred" [i, h, ctype, (σ ⟨"pdata", .msg⟩), (σ ⟨"meta", .fresh⟩)]), (σ ⟨"skI", .msg⟩)])])
      simp only [Msg.cls_app, List.map_cons, List.map_nil]
      grind
    · have fact := together Reference_SSI.deep.rules[13].actions[3] (List.getElem_mem (l := Reference_SSI.deep.rules[13].actions) (n := 3) (by decide))
      change tr.actionOccursAt ⟨"SignedCredentialOrigin", false, [Msg.cls Reference_SSI.deep.sig.equations (.app "scred" [(.app "cred" [(σ ⟨"i", .msg⟩), (σ ⟨"h", .msg⟩), (σ ⟨"ctype", .msg⟩), (σ ⟨"pdata", .msg⟩), (σ ⟨"meta", .fresh⟩)]), (.app "sign" [(.app "cred" [(σ ⟨"i", .msg⟩), (σ ⟨"h", .msg⟩), (σ ⟨"ctype", .msg⟩), (σ ⟨"pdata", .msg⟩), (σ ⟨"meta", .fresh⟩)]), (σ ⟨"skI", .msg⟩)])]), Msg.cls Reference_SSI.deep.sig.equations (σ ⟨"i", .msg⟩), Msg.cls Reference_SSI.deep.sig.equations (σ ⟨"skI", .msg⟩)]⟩ time_issued at fact
      change tr.actionOccursAt ⟨"SignedCredentialOrigin", false, [Msg.cls Reference_SSI.deep.sig.equations securedCredential, Msg.cls Reference_SSI.deep.sig.equations i, Msg.cls Reference_SSI.deep.sig.equations (σ ⟨"skI", .msg⟩)]⟩ time_issued
      try simp only [Msg.cls_app, List.map_cons, List.map_nil] at fact ⊢
      grind

#tamarin_check_axioms helper_issued_credential_has_standard_shape.proof
end Reference_SSI
