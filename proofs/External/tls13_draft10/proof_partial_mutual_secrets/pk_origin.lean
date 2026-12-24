import External.tls13_draft10.proof_partial_mutual_secrets.ReplaySetup
import TamarinDyLean.ProtocolProofs.FreeConstructors
import TamarinDyLean.ProtocolProofs.TermProjection

namespace TLS_13_secrets.pk_origin
open Tamarin.Semantics CausalPredecessor
private abbrev T := TLS_13_secrets.deep
private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) T.sig.equations
private theorem sigOK : TamarinDyLean.SigOK T.sig :=
  TamarinDyLean.SigOK.of_fragment Replay.bytes_disjoint Replay.confluent (TamarinDyLean.parts_of_report Replay.fragment).1

theorem proof : TLS_13_secrets.pk_origin := by
  intro tr adm θ _ actor _ ltk built i seen
  obtain ⟨j,xs,typed,⟨gen,fields⟩,lt⟩ := priorTermArguments T
    ⟨"GenLtk",false,[.arg 0,.app "pk" [.arg 1]]⟩ ⟨"UsePK",false,[.arg 0,.arg 1]⟩
    [⟨"Pk",true,[.arg 0,.arg 1]⟩] 2 (by decide +kernel) (by decide +kernel)
    (by intro h; contradiction) adm.1 seen (k := [cls actor,cls (.app "pk" [ltk])]) rfl
  change some [cls (xs 0),MsgE.applySym "pk" [cls (xs 1)]] = _ at fields
  have pieces := List.cons.inj (Option.some.inj fields)
  have pk : cls (.app "pk" [xs 1]) = cls (.app "pk" [ltk]) :=
    (Msg.cls_app "pk" [xs 1]).trans (List.cons.inj pieces.2).1
  have same := TamarinDyLean.free_application_argument sigOK (f := "pk") (by decide +kernel)
    (by change T.sig.hasSym "pk" 1 = true; decide) (by change T.sig.hasSym "pk" 1 = true; decide) pk 0 rfl rfl (typed 1) built
  change tr.actionOccursAt ⟨"GenLtk",false,[cls (xs 0),cls (xs 1)]⟩ j at gen
  change cls (xs 1) = cls ltk at same
  rw [pieces.1,same] at gen
  exact ⟨j,gen,lt⟩

#tamarin_check_axioms proof
end TLS_13_secrets.pk_origin
