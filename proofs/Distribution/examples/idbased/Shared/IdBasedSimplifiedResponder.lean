import Distribution.examples.idbased.Shared.IdBasedIBS4Origin
import TamarinDyLean.ProtocolProofs.ActionOrigin
import TamarinDyLean.ProtocolProofs.TupleTags

namespace IdBasedSimplifiedResponder
open Tamarin.Semantics

private abbrev roleField (p : Fact TheoryTerm) :=
  p.args[2]?.bind (TupleTags.rawField [.left])

/-- In the simplified IBS model every Commit has the initiator tag. The two
role constants remain distinct modulo the pairing and bilinear equations. -/
theorem absent (T : Theory)
    (equations : T.sig.equations.all BP_IBS_4.Signature.E.contains = true)
    (fstRule : Signature.pairing.rules[0] ∈ T.sig.equations)
    (sndRule : Signature.pairing.rules[1] ∈ T.sig.equations)
    (tags : (T.actionPatterns "Commit").all (fun p => roleField p == some (.pub "Initiator")) = true)
    {tr : Trace FV PV T.sig.equations} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {a b k : Msg FV PV} {i : Rat} :
    ¬ tr.actionOccursAt ⟨"Commit",false,[a.cls T.sig.equations,b.cls T.sig.equations,
      Msg.cls T.sig.equations (.app "pair" [.pub "Responder".toUTF8,.app "pair" [.pub "Initiator".toUTF8,k]])]⟩ i := by
  intro hit
  obtain ⟨p,mem,σ,_,same⟩ := Theory.action_origin valid hit
  have tag := beq_iff_eq.mp (List.all_eq_true.mp tags p mem)
  obtain ⟨term,slot,head⟩ := Option.bind_eq_some_iff.mp tag
  have projected := TupleTags.field_sound fstRule sndRule σ [.left] term (.pub "Initiator") head
  have args := congrArg (fun f : GFact FV PV T.sig.equations => f.args[2]?) same
  change (p.args.map (fun x => (x.inst σ).cls T.sig.equations))[2]? = some _ at args
  simp only [List.getElem?_map,slot,Option.map_some,Option.some.injEq] at args
  rw [args] at projected
  change MsgE.applySym "fst" [_] = _ at projected
  rw [TupleTags.left_pair fstRule] at projected
  exact BP_IBS_4.Signature.rolesDistinct (Msg.cls_eq_iff.mpr ((Msg.cls_eq_iff.mp projected.symm).mono
    (fun e he => List.contains_iff_mem.mp (List.all_eq_true.mp equations e he))))

end IdBasedSimplifiedResponder
