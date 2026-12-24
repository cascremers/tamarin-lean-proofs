import External.rhine.rhine_model.Trace
import TamarinDyLean.ProtocolProofs.RuleOccurrence

namespace RHINE_Protocol_NSDI23_Revision
open Tamarin.Semantics GroundExecution

set_option maxRecDepth 8192
private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) deep.sig.equations
private def zone (z : String) : Message := .app "zone" [.pub z.toUTF8]

/-- Every acceptance emits NameInZone at the same time. The enabled naming
restriction lists precisely Parent and ChildX as possible zones. -/
theorem noChildY {tr : Trace FV PV deep.sig.equations} (adm : deep.IsAdmissibleTrace tr)
    (θ : Valuation FV PV) (hθ : θ.RespectsSorts deep.sig) (epoch user name key ca l1 l2 : Message)
    (hName : name.Built deep.sig) (t : Rat)
    (event : tr.actionOccursAt ⟨"UserAcceptAnswer", false,
      [cls epoch, cls (zone "ChildY"), cls user, cls name, cls key, cls ca, cls l1, cls l2]⟩ t) : False := by
  obtain ⟨ep, he, σ, fire, eq⟩ := Theory.emitter_of_occurs adm.1 event
  change ep ∈ [(deep.rules[42], deep.rules[42].actions[15])] at he
  obtain rfl := List.mem_singleton.mp he
  have z := congrArg (fun f => (Fact.args f)[1]?) eq
  have n := congrArg (fun f => (Fact.args f)[3]?) eq
  change some (cls (σ ⟨"zone", .msg⟩)) = some (cls (zone "ChildY")) at z
  change some (cls (σ ⟨"qname", .msg⟩)) = some (cls name) at n
  have together := fire.together deep.rules[42].actions[14] (List.getElem_mem ..)
  change tr.actionOccursAt ⟨"NameInZone", false, [cls (σ ⟨"zone", .msg⟩), cls (σ ⟨"qname", .msg⟩)]⟩ t at together
  rw [Option.some.inj z, Option.some.inj n] at together
  have bounds := adm.2 Naming_Structure.deep (List.getElem_mem (l := deep.restrictions) (n := 5) (by decide)) θ hθ
  have domains : (zone "ChildY").Built deep.sig := Value.built (.app "zone" [.pub "ChildY"] (by decide))
  rcases bounds (zone "ChildY") domains name hName t together with parent | child
  · exact distinctMessages (zone "ChildY") (zone "Parent") (by decide +kernel) (Msg.cls_eq_iff.mpr parent.1)
  · exact distinctMessages (zone "ChildY") (zone "ChildX") (by decide +kernel) (Msg.cls_eq_iff.mpr child.1)

end RHINE_Protocol_NSDI23_Revision
