import External.ssi_reference.ss_theory.ReplaySetup
import TamarinDyLean.ProtocolProofs.ActionOrigin
import TamarinDyLean.ProtocolProofs.QuotientApplication

namespace Reference_SSI
open Tamarin.Semantics

theorem ST3_presentation_is_bound_to_current_request.proof : ST3_presentation_is_bound_to_current_request := by
  intro tr admissible θ _ pid _ h _ v _ presentation _ req _ time_sent event
  obtain ⟨frame, origin, σ, sorted, eqn, together⟩ := Theory.action_frame admissible.1 event
  change frame ∈ [(Reference_SSI.deep.rules[25].actions[1], Reference_SSI.deep.rules[25].actions),
    (Reference_SSI.deep.rules[26].actions[1], Reference_SSI.deep.rules[26].actions)] at origin
  simp only [List.mem_cons, List.not_mem_nil, or_false] at origin
  rcases origin with rfl | rfl
  · have hargs := congrArg Fact.args eqn
    change [Msg.cls Reference_SSI.deep.sig.equations (σ ⟨"pid", .msg⟩), Msg.cls Reference_SSI.deep.sig.equations (σ ⟨"h", .msg⟩), Msg.cls Reference_SSI.deep.sig.equations (σ ⟨"v", .msg⟩), Msg.cls Reference_SSI.deep.sig.equations (.app "pres" [(σ ⟨"h", .msg⟩), (σ ⟨"v", .msg⟩), (σ ⟨"pid", .msg⟩), (σ ⟨"req", .msg⟩), (.app "cons" [(σ ⟨"firstItem", .msg⟩), (σ ⟨"remainingItems", .msg⟩)]), (.app "binding_proof" [(σ ⟨"h", .msg⟩), (σ ⟨"v", .msg⟩), (σ ⟨"pid", .msg⟩), (σ ⟨"req", .msg⟩), (.app "cons" [(σ ⟨"firstItem", .msg⟩), (σ ⟨"remainingItems", .msg⟩)])])]), Msg.cls Reference_SSI.deep.sig.equations (σ ⟨"req", .msg⟩)] = [Msg.cls Reference_SSI.deep.sig.equations pid, Msg.cls Reference_SSI.deep.sig.equations h, Msg.cls Reference_SSI.deep.sig.equations v, Msg.cls Reference_SSI.deep.sig.equations presentation, Msg.cls Reference_SSI.deep.sig.equations req] at hargs
    simp only [List.cons.injEq, and_true] at hargs
    obtain ⟨h0, h1, h2, h3, h4⟩ := hargs
    simp only [Msg.cls_app, List.map_cons, List.map_nil] at h3
    refine ⟨(σ ⟨"firstItem", .msg⟩), (Term.inst_built (sig := Reference_SSI.deep.sig) (by intro h; contradiction) sorted (.var ⟨"firstItem", .msg⟩) (by decide)), (σ ⟨"remainingItems", .msg⟩), (Term.inst_built (sig := Reference_SSI.deep.sig) (by intro h; contradiction) sorted (.var ⟨"remainingItems", .msg⟩) (by decide)), time_sent, ?_, ?_, ?_⟩
    · have fact := together Reference_SSI.deep.rules[25].actions[0] (List.getElem_mem (l := Reference_SSI.deep.rules[25].actions) (n := 0) (by decide))
      change tr.actionOccursAt ⟨"PresentationGenerated", false, [Msg.cls Reference_SSI.deep.sig.equations (σ ⟨"pid", .msg⟩), Msg.cls Reference_SSI.deep.sig.equations (σ ⟨"h", .msg⟩), Msg.cls Reference_SSI.deep.sig.equations (σ ⟨"v", .msg⟩), Msg.cls Reference_SSI.deep.sig.equations (.app "pres" [(σ ⟨"h", .msg⟩), (σ ⟨"v", .msg⟩), (σ ⟨"pid", .msg⟩), (σ ⟨"req", .msg⟩), (.app "cons" [(σ ⟨"firstItem", .msg⟩), (σ ⟨"remainingItems", .msg⟩)]), (.app "binding_proof" [(σ ⟨"h", .msg⟩), (σ ⟨"v", .msg⟩), (σ ⟨"pid", .msg⟩), (σ ⟨"req", .msg⟩), (.app "cons" [(σ ⟨"firstItem", .msg⟩), (σ ⟨"remainingItems", .msg⟩)])])]), Msg.cls Reference_SSI.deep.sig.equations (σ ⟨"req", .msg⟩)]⟩ time_sent at fact
      change tr.actionOccursAt ⟨"PresentationGenerated", false, [Msg.cls Reference_SSI.deep.sig.equations pid, Msg.cls Reference_SSI.deep.sig.equations h, Msg.cls Reference_SSI.deep.sig.equations v, Msg.cls Reference_SSI.deep.sig.equations (.app "pres" [h, v, pid, req, (.app "cons" [(σ ⟨"firstItem", .msg⟩), (σ ⟨"remainingItems", .msg⟩)]), (.app "binding_proof" [h, v, pid, req, (.app "cons" [(σ ⟨"firstItem", .msg⟩), (σ ⟨"remainingItems", .msg⟩)])])]), Msg.cls Reference_SSI.deep.sig.equations req]⟩ time_sent
      try simp only [Msg.cls_app, List.map_cons, List.map_nil] at fact ⊢
      first | exact fact | simpa only [h0, h1, h2, h3, h4] using fact | grind
    · apply Msg.cls_eq_iff.mp
      change Msg.cls Reference_SSI.deep.sig.equations presentation = Msg.cls Reference_SSI.deep.sig.equations (.app "pres" [h, v, pid, req, (.app "cons" [(σ ⟨"firstItem", .msg⟩), (σ ⟨"remainingItems", .msg⟩)]), (.app "binding_proof" [h, v, pid, req, (.app "cons" [(σ ⟨"firstItem", .msg⟩), (σ ⟨"remainingItems", .msg⟩)])])])
      simp only [Msg.cls_app, List.map_cons, List.map_nil]
      first | rfl | solve | subst_vars; rfl | grind
    · rfl
  · have hargs := congrArg Fact.args eqn
    change [Msg.cls Reference_SSI.deep.sig.equations (σ ⟨"pid", .msg⟩), Msg.cls Reference_SSI.deep.sig.equations (σ ⟨"h", .msg⟩), Msg.cls Reference_SSI.deep.sig.equations (σ ⟨"v", .msg⟩), Msg.cls Reference_SSI.deep.sig.equations (.app "pres" [(σ ⟨"h", .msg⟩), (σ ⟨"v", .msg⟩), (σ ⟨"pid", .msg⟩), (σ ⟨"req", .msg⟩), (.app "cons" [(σ ⟨"firstItem", .msg⟩), (σ ⟨"remainingItems", .msg⟩)]), (.app "binding_proof" [(σ ⟨"h", .msg⟩), (σ ⟨"v", .msg⟩), (σ ⟨"pid", .msg⟩), (σ ⟨"req", .msg⟩), (.app "cons" [(σ ⟨"firstItem", .msg⟩), (σ ⟨"remainingItems", .msg⟩)])])]), Msg.cls Reference_SSI.deep.sig.equations (σ ⟨"req", .msg⟩)] = [Msg.cls Reference_SSI.deep.sig.equations pid, Msg.cls Reference_SSI.deep.sig.equations h, Msg.cls Reference_SSI.deep.sig.equations v, Msg.cls Reference_SSI.deep.sig.equations presentation, Msg.cls Reference_SSI.deep.sig.equations req] at hargs
    simp only [List.cons.injEq, and_true] at hargs
    obtain ⟨h0, h1, h2, h3, h4⟩ := hargs
    simp only [Msg.cls_app, List.map_cons, List.map_nil] at h3
    refine ⟨(σ ⟨"firstItem", .msg⟩), (Term.inst_built (sig := Reference_SSI.deep.sig) (by intro h; contradiction) sorted (.var ⟨"firstItem", .msg⟩) (by decide)), (σ ⟨"remainingItems", .msg⟩), (Term.inst_built (sig := Reference_SSI.deep.sig) (by intro h; contradiction) sorted (.var ⟨"remainingItems", .msg⟩) (by decide)), time_sent, ?_, ?_, ?_⟩
    · have fact := together Reference_SSI.deep.rules[26].actions[0] (List.getElem_mem (l := Reference_SSI.deep.rules[26].actions) (n := 0) (by decide))
      change tr.actionOccursAt ⟨"PresentationGenerated", false, [Msg.cls Reference_SSI.deep.sig.equations (σ ⟨"pid", .msg⟩), Msg.cls Reference_SSI.deep.sig.equations (σ ⟨"h", .msg⟩), Msg.cls Reference_SSI.deep.sig.equations (σ ⟨"v", .msg⟩), Msg.cls Reference_SSI.deep.sig.equations (.app "pres" [(σ ⟨"h", .msg⟩), (σ ⟨"v", .msg⟩), (σ ⟨"pid", .msg⟩), (σ ⟨"req", .msg⟩), (.app "cons" [(σ ⟨"firstItem", .msg⟩), (σ ⟨"remainingItems", .msg⟩)]), (.app "binding_proof" [(σ ⟨"h", .msg⟩), (σ ⟨"v", .msg⟩), (σ ⟨"pid", .msg⟩), (σ ⟨"req", .msg⟩), (.app "cons" [(σ ⟨"firstItem", .msg⟩), (σ ⟨"remainingItems", .msg⟩)])])]), Msg.cls Reference_SSI.deep.sig.equations (σ ⟨"req", .msg⟩)]⟩ time_sent at fact
      change tr.actionOccursAt ⟨"PresentationGenerated", false, [Msg.cls Reference_SSI.deep.sig.equations pid, Msg.cls Reference_SSI.deep.sig.equations h, Msg.cls Reference_SSI.deep.sig.equations v, Msg.cls Reference_SSI.deep.sig.equations (.app "pres" [h, v, pid, req, (.app "cons" [(σ ⟨"firstItem", .msg⟩), (σ ⟨"remainingItems", .msg⟩)]), (.app "binding_proof" [h, v, pid, req, (.app "cons" [(σ ⟨"firstItem", .msg⟩), (σ ⟨"remainingItems", .msg⟩)])])]), Msg.cls Reference_SSI.deep.sig.equations req]⟩ time_sent
      try simp only [Msg.cls_app, List.map_cons, List.map_nil] at fact ⊢
      first | exact fact | simpa only [h0, h1, h2, h3, h4] using fact | grind
    · apply Msg.cls_eq_iff.mp
      change Msg.cls Reference_SSI.deep.sig.equations presentation = Msg.cls Reference_SSI.deep.sig.equations (.app "pres" [h, v, pid, req, (.app "cons" [(σ ⟨"firstItem", .msg⟩), (σ ⟨"remainingItems", .msg⟩)]), (.app "binding_proof" [h, v, pid, req, (.app "cons" [(σ ⟨"firstItem", .msg⟩), (σ ⟨"remainingItems", .msg⟩)])])])
      simp only [Msg.cls_app, List.map_cons, List.map_nil]
      first | rfl | solve | subst_vars; rfl | grind
    · rfl

#tamarin_check_axioms ST3_presentation_is_bound_to_current_request.proof
end Reference_SSI
