import External.ssi_reference.ss_theory.PrivateTags
import TamarinDyLean.Replay.Kernel

namespace Reference_SSI
open Tamarin.Semantics GroundExecution CausalPredecessor PrivateOrigin

theorem presentation_origin.proof : presentation_origin := by
  intro tr adm θ _ v _ pid _ presentation _ req _ received arrived
  let cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) Reference_SSI.deep.sig.equations
  obtain ⟨entry, emitter, σ, firing, eqn⟩ := Theory.emitter_of_occurs adm.1 arrived
  change entry ∈ [(Reference_SSI.deep.rules[27], Reference_SSI.deep.rules[27].actions[0])] at emitter
  obtain rfl := List.mem_singleton.mp emitter
  have receivedArgs := congrArg Fact.args eqn
  change [cls (σ ⟨"v", .msg⟩), cls (σ ⟨"pid", .msg⟩), cls (.app "pres" [(σ ⟨"h", .msg⟩), (σ ⟨"v", .msg⟩), (σ ⟨"pid", .msg⟩), (σ ⟨"req", .msg⟩), (σ ⟨"items", .msg⟩), (.app "binding_proof" [(σ ⟨"h", .msg⟩), (σ ⟨"v", .msg⟩), (σ ⟨"pid", .msg⟩), (σ ⟨"req", .msg⟩), (σ ⟨"items", .msg⟩)])]), cls (σ ⟨"req", .msg⟩)] = [cls v, cls pid, cls presentation, cls req] at receivedArgs
  simp only [List.cons.injEq, and_true] at receivedArgs
  let wanted : List Message := [signingAlgebra.eval (σ ⟨"h", .msg⟩), signingAlgebra.eval (σ ⟨"v", .msg⟩), signingAlgebra.eval (σ ⟨"pid", .msg⟩), signingAlgebra.eval (σ ⟨"req", .msg⟩), signingAlgebra.eval (σ ⟨"items", .msg⟩)]
  let token : Message := .app "binding_proof" wanted
  let src : GFact FV PV Reference_SSI.deep.sig.equations := ⟨"PresentationSent", false, [cls (σ ⟨"pid", .msg⟩), cls (σ ⟨"h", .msg⟩), cls (σ ⟨"v", .msg⟩), cls (.app "pres" [(σ ⟨"h", .msg⟩), (σ ⟨"v", .msg⟩), (σ ⟨"pid", .msg⟩), (σ ⟨"req", .msg⟩), (σ ⟨"items", .msg⟩), (.app "binding_proof" [(σ ⟨"h", .msg⟩), (σ ⟨"v", .msg⟩), (σ ⟨"pid", .msg⟩), (σ ⟨"req", .msg⟩), (σ ⟨"items", .msg⟩)])]), cls (σ ⟨"req", .msg⟩)]⟩
  have origins := propagates (sig := Reference_SSI.deep.sig) PrivateTags.respects "binding_proof" (by decide) wanted
    (Reference_SSI.deep.protocolAndDeductionRules ++ [freshRule]) (· = src) (by
      intro rule site mem τ sorted hit
      change (rule, site) ∈ [(Reference_SSI.deep.rules[25], ⟨true, (.app "binding_proof" [(.var ⟨"h", .msg⟩), (.var ⟨"v", .msg⟩), (.var ⟨"pid", .msg⟩), (.var ⟨"req", .msg⟩), (.app "cons" [(.var ⟨"firstItem", .msg⟩), (.var ⟨"remainingItems", .msg⟩)])])⟩),
        (Reference_SSI.deep.rules[26], ⟨true, (.app "binding_proof" [(.var ⟨"h", .msg⟩), (.var ⟨"v", .msg⟩), (.var ⟨"pid", .msg⟩), (.var ⟨"req", .msg⟩), (.app "cons" [(.var ⟨"firstItem", .msg⟩), (.var ⟨"remainingItems", .msg⟩)])])⟩)] at mem
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
      rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · change (.app "binding_proof" [signingAlgebra.eval (τ ⟨"h", .msg⟩), signingAlgebra.eval (τ ⟨"v", .msg⟩), signingAlgebra.eval (τ ⟨"pid", .msg⟩), signingAlgebra.eval (τ ⟨"req", .msg⟩), signingAlgebra.eval (.app "cons" [(τ ⟨"firstItem", .msg⟩), (τ ⟨"remainingItems", .msg⟩)])] : Message) = .app "binding_proof" wanted at hit
        have parts := (Term.app.inj hit).2
        simp only [wanted, List.cons.injEq, and_true] at parts
        obtain ⟨holder, verifier, session, request, items⟩ := parts
        have holderEq := PrivateTags.class_eq holder
        have verifierEq := PrivateTags.class_eq verifier
        have sessionEq := PrivateTags.class_eq session
        have requestEq := PrivateTags.class_eq request
        have itemsEq := PrivateTags.class_eq items
        refine ⟨_, List.mem_map_of_mem (List.getElem_mem (l := Reference_SSI.deep.rules[25].actions) (n := 1) (by decide)), ?_⟩
        change ⟨"PresentationSent", false, [cls (τ ⟨"pid", .msg⟩), cls (τ ⟨"h", .msg⟩), cls (τ ⟨"v", .msg⟩), cls (.app "pres" [(τ ⟨"h", .msg⟩), (τ ⟨"v", .msg⟩), (τ ⟨"pid", .msg⟩), (τ ⟨"req", .msg⟩), (.app "cons" [(τ ⟨"firstItem", .msg⟩), (τ ⟨"remainingItems", .msg⟩)]), (.app "binding_proof" [(τ ⟨"h", .msg⟩), (τ ⟨"v", .msg⟩), (τ ⟨"pid", .msg⟩), (τ ⟨"req", .msg⟩), (.app "cons" [(τ ⟨"firstItem", .msg⟩), (τ ⟨"remainingItems", .msg⟩)])])]), cls (τ ⟨"req", .msg⟩)]⟩ = src
        dsimp only [src]
        simp only [cls, Msg.cls_app, List.map_cons, List.map_nil] at *
        grind
      · change (.app "binding_proof" [signingAlgebra.eval (τ ⟨"h", .msg⟩), signingAlgebra.eval (τ ⟨"v", .msg⟩), signingAlgebra.eval (τ ⟨"pid", .msg⟩), signingAlgebra.eval (τ ⟨"req", .msg⟩), signingAlgebra.eval (.app "cons" [(τ ⟨"firstItem", .msg⟩), (τ ⟨"remainingItems", .msg⟩)])] : Message) = .app "binding_proof" wanted at hit
        have parts := (Term.app.inj hit).2
        simp only [wanted, List.cons.injEq, and_true] at parts
        obtain ⟨holder, verifier, session, request, items⟩ := parts
        have holderEq := PrivateTags.class_eq holder
        have verifierEq := PrivateTags.class_eq verifier
        have sessionEq := PrivateTags.class_eq session
        have requestEq := PrivateTags.class_eq request
        have itemsEq := PrivateTags.class_eq items
        refine ⟨_, List.mem_map_of_mem (List.getElem_mem (l := Reference_SSI.deep.rules[26].actions) (n := 1) (by decide)), ?_⟩
        change ⟨"PresentationSent", false, [cls (τ ⟨"pid", .msg⟩), cls (τ ⟨"h", .msg⟩), cls (τ ⟨"v", .msg⟩), cls (.app "pres" [(τ ⟨"h", .msg⟩), (τ ⟨"v", .msg⟩), (τ ⟨"pid", .msg⟩), (τ ⟨"req", .msg⟩), (.app "cons" [(τ ⟨"firstItem", .msg⟩), (τ ⟨"remainingItems", .msg⟩)]), (.app "binding_proof" [(τ ⟨"h", .msg⟩), (τ ⟨"v", .msg⟩), (τ ⟨"pid", .msg⟩), (τ ⟨"req", .msg⟩), (.app "cons" [(τ ⟨"firstItem", .msg⟩), (τ ⟨"remainingItems", .msg⟩)])])]), cls (τ ⟨"req", .msg⟩)]⟩ = src
        dsimp only [src]
        simp only [cls, Msg.cls_app, List.map_cons, List.map_nil] at *
        grind)
  have premise : Has (marked PrivateTags.respects token) (Reference_SSI.deep.rules[27].inst Reference_SSI.deep.sig.equations σ).premises := by
    refine ⟨_, List.mem_map_of_mem (List.getElem_mem (l := Reference_SSI.deep.rules[27].premises) (n := 1) (by decide)), ?_⟩
    apply (marked_inst PrivateTags.respects token _ σ).mpr
    refine ⟨_, .head _, ?_⟩
    change Within token (.app "pres" [signingAlgebra.eval (σ ⟨"h", .msg⟩), signingAlgebra.eval (σ ⟨"v", .msg⟩), signingAlgebra.eval (σ ⟨"pid", .msg⟩), signingAlgebra.eval (σ ⟨"req", .msg⟩), signingAlgebra.eval (σ ⟨"items", .msg⟩), token])
    exact .child (List.getElem_mem (n := 5) (by exact Nat.lt_succ_self 5)) .here
  obtain ⟨sent, _, occurred, rfl, earlier⟩ := firing.before _ _ origins premise
  refine ⟨(σ ⟨"h", .msg⟩), firing.sorted ⟨"h", .msg⟩, sent, ?_, earlier⟩
  change tr.actionOccursAt ⟨"PresentationSent", false, [cls pid, cls (σ ⟨"h", .msg⟩), cls v, cls presentation, cls req]⟩ sent
  dsimp only [src] at occurred
  grind

#tamarin_check_axioms presentation_origin.proof
end Reference_SSI
