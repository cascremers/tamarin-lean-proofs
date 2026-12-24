import External.mpinspector_gcp.gcptamarin.Theory
import TamarinDyLean.ProtocolProofs.PairRoute
import TamarinDyLean.Replay.Kernel

namespace GCPIOT.dev_conn_loop_a
open Tamarin.Semantics CausalPredecessor

private abbrev sourceTheory := GCPIOT.deep
private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations

theorem proof : GCPIOT.dev_conn_loop_a := by
  intro tr adm θ _ x _ y _ session _ transition _ t seen
  obtain ⟨prior, xs, _, ⟨act,same⟩, earlier⟩ := PairRoute.priorArguments sourceTheory
    ⟨"Loop_dev_Connect_Enter", false, [.arg 0, .arg 1, .arg 2]⟩ ⟨"Loop_dev_Connect_Body", false, [.arg 0, .arg 1, .arg 3]⟩
    [⟨"St_dev_1_Connected", false, [.app "fst" [.arg 2], .app "snd" [.app "snd" [.app "snd" [.arg 0]]], .app "snd" [.arg 2]]⟩,
     ⟨"St_dev_2_0_WaitSuback", false, [.app "fst" [.arg 2], .app "snd" [.app "snd" [.app "snd" [.arg 0]]], .app "snd" [.arg 2]]⟩,
     ⟨"St_dev_2_1_WaitUnsuback", false, [.app "fst" [.arg 2], .app "snd" [.app "snd" [.app "snd" [.arg 0]]], .app "snd" [.arg 2]]⟩,
     ⟨"St_dev_2_Subscribed", false, [.app "fst" [.arg 2], .app "snd" [.app "snd" [.app "snd" [.arg 0]]], .app "snd" [.arg 2]]⟩,
     ⟨"St_dev_3_0_WaitPuback", false, [.app "fst" [.arg 2], .app "fst" [.arg 4], .app "snd" [.arg 2]]⟩] 3
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro h; contradiction) adm.1 seen (k := [cls x,cls y,cls session]) rfl
  change some [cls (xs 0),cls (xs 1),cls (xs 2)] = some [cls x,cls y,cls session] at same
  change tr.actionOccursAt ⟨"Loop_dev_Connect_Enter",false,[cls (xs 0),cls (xs 1),cls (xs 2)]⟩ prior at act
  rw [Option.some.inj same] at act
  exact ⟨prior,act,earlier⟩

#tamarin_check_axioms proof
end GCPIOT.dev_conn_loop_a
