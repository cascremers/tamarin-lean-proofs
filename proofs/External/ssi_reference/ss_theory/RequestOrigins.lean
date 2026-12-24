import External.ssi_reference.ss_theory.PrivateTags
import TamarinDyLean.ProtocolProofs.FreshDetermines
import TamarinDyLean.ProtocolProofs.PremiseArguments

namespace Reference_SSI.RequestOrigins

open Tamarin.Semantics GroundExecution CausalPredecessor
abbrev E := Reference_SSI.deep.sig.equations
abbrev C := MsgE FV PV E
abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E

def nonceOf (request : C) : Option C :=
  match signingAlgebra.onClass PrivateTags.respects request with
  | .app "pres_req" [_, _, _, _, n] => some (cls n)
  | _ => none

theorem nonce_of_request (v h c attrs n : Message) :
    nonceOf (cls (.app "pres_req" [v, h, c, attrs, n])) = some (cls n) := by
  change some (cls (signingAlgebra.eval n)) = _
  exact congrArg some (signingAlgebra_class PrivateTags.equations n)

def Occurs (tr : Trace FV PV E) (pid nonce : C) : Prop :=
  ∃ q f, tr.actionOccursAt f q ∧ f.name = "PresentationRequested" ∧
    f.args[0]? = some pid ∧ f.args[3]?.bind nonceOf = some nonce

theorem of_event {tr : Trace FV PV E} {t : Rat} {xs : Fin 4 → Message} {p req n : C}
    (seen : tr.actionOccursAt ⟨"PresentationRequested", false,
      [cls (xs 0), cls (xs 1), cls (xs 2), cls (xs 3)]⟩ t)
    (pid : cls (xs 0) = p) (request : cls (xs 3) = req) (nonce : nonceOf req = some n) :
    Occurs tr p n := by
  refine ⟨_, _, seen, rfl, congrArg some pid, ?_⟩
  change nonceOf (cls (xs 3)) = _
  rwa [request]

private theorem consumes {g : GroundRuleInstance FV PV E}
    (inst : IsGroundInstance Reference_SSI.deep.sig (Reference_SSI.deep.protocolAndDeductionRules ++ [freshRule]) g)
    {f : GFact FV PV E} (inside : f ∈ g.actions) (name : f.name = "PresentationRequested") {n : C}
    (key : f.args[3]?.bind nonceOf = some n) : ⟨"Fr", false, [n]⟩ ∈ g.premises := by
  obtain ⟨r, hr, θ, _, rfl⟩ := inst
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp inside
  have emitter : (r, a) ∈ Reference_SSI.deep.emitters "PresentationRequested" :=
    List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr ⟨a,
      List.mem_filter.mpr ⟨ha, beq_iff_eq.mpr name⟩, rfl⟩⟩
  change (r, a) ∈ [(Reference_SSI.deep.rules[16], Reference_SSI.deep.rules[16].actions[0])] at emitter
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp emitter)
  change nonceOf (cls (.app "pres_req" [θ ⟨"v", .msg⟩, θ ⟨"h", .msg⟩, .pub "credentialType".toUTF8,
    θ ⟨"reqAttrs", .fresh⟩, θ ⟨"n", .fresh⟩])) = some n at key
  rw [nonce_of_request, Option.some.injEq] at key
  subst n
  exact List.mem_map_of_mem (List.getElem_mem (l := Reference_SSI.deep.rules[16].premises) (n := 5) (by decide))

theorem same_session {tr : Trace FV PV E}
    (valid : IsTrace Reference_SSI.deep.sig Reference_SSI.deep.protocolAndDeductionRules tr)
    {p p' n : C} (first : Occurs tr p n) (second : Occurs tr p' n) : p = p' := by
  obtain ⟨t, f, hf, nf, hp, hk⟩ := first
  obtain ⟨t', f', hf', nf', hp', hk'⟩ := second
  have equal := Theory.action_determined_by_fresh valid (by decide +kernel) "PresentationRequested"
    (by decide +kernel) n nf nf' (fun g gi hm => hm.elim
      (fun h => consumes gi h nf hk) (fun h => consumes gi h nf' hk')) hf hf'
  obtain rfl := equal
  exact Option.some.inj (hp.symm.trans hp')

abbrev requestView : TermProjection := ⟨"PresentationRequested", false, [.arg 0, .arg 3]⟩

private theorem from_rows {tr : Trace FV PV E} {t : Rat} {xs : Fin 4 → Message} {p req n : C}
    (seen : tr.actionOccursAt ⟨"PresentationRequested", false, (List.ofFn xs).map cls⟩ t)
    (keys : TermProjection.ground E requestView ⟨"PresentationRequested", false,
      (List.ofFn xs).map cls⟩ = some [p, req]) (nonce : nonceOf req = some n) : Occurs tr p n := by
  change some [cls (xs 0), cls (xs 3)] = some [p, req] at keys
  simp only [Option.some.injEq, List.cons.injEq, and_true] at keys
  exact of_event seen keys.1 keys.2 nonce

theorem of_added {tr : Trace FV PV E}
    (valid : IsTrace Reference_SSI.deep.sig Reference_SSI.deep.protocolAndDeductionRules tr)
    {t : Rat} {f : GFact FV PV E} {p req n : C} (seen : tr.actionOccursAt f t)
    (keys : TermProjection.ground E ⟨"CredentialAddedToPresentation", false, [.arg 0, .arg 3]⟩ f = some [p, req])
    (nonce : nonceOf req = some n) : Occurs tr p n := by
  obtain ⟨_, _, _, ⟨act, used⟩, _⟩ := priorTermArguments Reference_SSI.deep requestView _ 
    [
    ⟨"PendingWalletPresentationRequest", false, [.arg 0, .arg 4]⟩,
    ⟨"PresentationBuild0", false, [.arg 0, .arg 4]⟩,
    ⟨"PresentationBuild1", false, [.arg 0, .arg 4]⟩,
    ⟨"PresentationBuildAdding1", false, [.arg 0, .arg 4]⟩,
    ⟨"PresentationBuildAdding2", false, [.arg 0, .arg 4]⟩,
    ⟨"PresentationBuildConsented1", false, [.arg 0, .arg 4]⟩,
    ⟨"PresentationBuildConsented2", false, [.arg 0, .arg 4]⟩,
    ⟨"WalletPresentationRequest", false, [.arg 0, .arg 4]⟩] 4 (by decide +kernel) (by decide +kernel) (by intro h; contradiction)
    valid seen keys
  exact from_rows act used nonce

abbrev pending : List TermProjection := [
    ⟨"PendingPresentationVerification0", false, [.arg 1, .arg 3]⟩,
    ⟨"PendingPresentationVerification1", false, [.arg 1, .arg 3]⟩,
    ⟨"VerificationInProgress1", false, [.arg 1, .arg 3]⟩,
    ⟨"VerifierPresentationRequest", false, [.arg 0, .arg 3]⟩]

theorem of_pending {tr : Trace FV PV E}
    (valid : IsTrace Reference_SSI.deep.sig Reference_SSI.deep.protocolAndDeductionRules tr)
    {t : Rat} {r : Rule} {θ : GSubst FV PV} (firing : RuleOccurrence Reference_SSI.deep tr t r θ)
    (prem : Fact TheoryTerm) (member : prem ∈ r.premises) (v : TermProjection) (tracked : v ∈ pending)
    {p req n : C} (keys : TermProjection.ground E v (prem.inst E θ) = some [p, req])
    (nonce : nonceOf req = some n) : Occurs tr p n := by
  obtain ⟨_, _, _, ⟨act, used⟩, _⟩ := premiseArguments Reference_SSI.deep requestView v pending 4
    (by decide +kernel) (by decide +kernel) (by intro h; contradiction) valid firing prem member tracked keys
  exact from_rows act used nonce

end Reference_SSI.RequestOrigins
