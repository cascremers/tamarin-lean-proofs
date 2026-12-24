import External.rhine.rhine_model.SignatureChecks
import TamarinDyLean.ProtocolProofs.FreshDetermines

namespace RHINE_Protocol_NSDI23_Revision.ChildKeys
open Tamarin.Semantics GroundExecution CausalPredecessor SignatureChecks

private def fields (name : String) (indices : List Nat) (persistent := false) : Projection :=
  ⟨name, persistent, some indices⟩

private def delegation := fields "ChildZoneDelegated" [3,4]
private def update := fields "ChildZoneUpdated" [2,3]

/-- Both the setup and update state machines preserve the child name and its original key. -/
private def route : Route := ⟨[⟨"KeyGen",false,none⟩],
  [fields "ChildInitSelector" [0,1], fields "C_St_0" [2,3], fields "C_St_1" [0,1],
   fields "C_St_2" [0,1], fields "ZSk_C" [0,1] true, fields "C_Upd_1" [0,1]],
  [delegation,update]⟩

private theorem registration {tr : Trace FV PV E} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {c k : Q} {f t} (seen : tr.actionOccursAt f t) (target : Matches route.targets [c,k] f) :
    ∃ u, tr.actionOccursAt (row "KeyGen" [c,k]) u := by
  obtain ⟨u,s,ev,matchKey,_⟩ := Route.sound route (by decide +kernel) [c,k] valid seen target
  obtain rfl := matches_full.mp matchKey
  exact ⟨u,ev⟩

/-- SingleKeyPerName equates registration times. Each registration rule has a single
KeyGen action, so the two occurrences agree on the key as well. -/
theorem originalKey {tr : Trace FV PV E} (adm : T.IsAdmissibleTrace tr)
    {c old actual : Message} (hc : c.Built T.sig) (ho : old.Built T.sig) (ha : actual.Built T.sig)
    {a b p ca l1 l2 i x y newKey ca' l1' l2' j}
    (delegated : tr.actionOccursAt (row "ChildZoneDelegated" [a,b,p,cls c,cls old,ca,l1,l2]) i)
    (updated : tr.actionOccursAt (row "ChildZoneUpdated" [x,y,cls c,cls actual,newKey,ca',l1',l2']) j) :
    cls old = cls actual := by
  obtain ⟨u,first⟩ := registration adm.1 delegated ⟨delegation,.head _,rfl⟩
  obtain ⟨v,second⟩ := registration adm.1 updated ⟨update,.tail _ (.head _),rfl⟩
  let env : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨env.subst,fun _ => 0⟩
  have once := adm.2 SingleKeyPerName.deep (List.getElem_mem (l := T.restrictions) (n := 4) (by decide)) θ env.sorted
  obtain rfl : u = v := once c hc old ho actual ha u v ⟨first,second⟩
  have same := Theory.sameTimeAction adm.1 "KeyGen" (by decide +kernel) rfl rfl first second
  exact Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[1]?) same)

end RHINE_Protocol_NSDI23_Revision.ChildKeys
