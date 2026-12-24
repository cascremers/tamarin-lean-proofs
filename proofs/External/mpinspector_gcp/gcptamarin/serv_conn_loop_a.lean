import External.mpinspector_gcp.gcptamarin.Theory
import TamarinDyLean.ProtocolProofs.PairRoute
import TamarinDyLean.Replay.Kernel

namespace GCPIOT.serv_conn_loop_a
open Tamarin.Semantics CausalPredecessor

private abbrev sourceTheory := GCPIOT.deep
private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations

theorem proof : GCPIOT.serv_conn_loop_a := by
  intro tr adm θ _ x _ y _ session _ transition _ t seen
  obtain ⟨prior, xs, _, ⟨act,same⟩, earlier⟩ := PairRoute.priorArguments sourceTheory
    ⟨"Loop_serv_Connect_Enter", false, [.arg 0, .arg 1, .arg 2]⟩ ⟨"Loop_serv_Connect_Body", false, [.arg 0, .arg 1, .arg 3]⟩
    [⟨"St_serv_1_Connected", false, [.app "fst" [.arg 2], .app "snd" [.app "snd" [.app "snd" [.arg 0]]], .app "snd" [.arg 2]]⟩,
     ⟨"St_serv_2_Subcribed", false, [.app "fst" [.arg 3], .app "snd" [.app "snd" [.app "snd" [.arg 0]]], .app "snd" [.arg 3]]⟩] 3
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro h; contradiction) adm.1 seen (k := [cls x,cls y,cls session]) rfl
  change some [cls (xs 0),cls (xs 1),cls (xs 2)] = some [cls x,cls y,cls session] at same
  change tr.actionOccursAt ⟨"Loop_serv_Connect_Enter",false,[cls (xs 0),cls (xs 1),cls (xs 2)]⟩ prior at act
  rw [Option.some.inj same] at act
  exact ⟨prior,act,earlier⟩

#tamarin_check_axioms proof
end GCPIOT.serv_conn_loop_a
