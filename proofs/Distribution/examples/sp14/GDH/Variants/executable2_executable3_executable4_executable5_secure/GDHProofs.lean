import Distribution.examples.sp14.GDH.Variants.executable2_executable3_executable4_executable5_secure.Theory
import TamarinDyLean.ProtocolProofs.FiringOrigin
import TamarinDyLean.Replay.Kernel

namespace GDH_executable2_executable3_executable4_executable5_secure
open Tamarin.Semantics

private abbrev T := GDH_executable2_executable3_executable4_executable5_secure.deep
private abbrev R := T.rules
private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) T.sig.equations

theorem Esk_fresh_name_proof : Esk_fresh_name := by
  intro tr adm θ _ time x _ r _ gid _ seen
  obtain ⟨ep,he,σ,fire,eq⟩ := T.firing_of_action adm.1 seen
  change ep ∈ [(R[2],R[2].actions[3])] at he
  obtain rfl := List.mem_singleton.mp he
  have data := congrArg (fun f : GFact FV PV T.sig.equations => f.args[2]?) eq
  change some (cls (σ ⟨"esk",.fresh⟩)) = some (cls x) at data
  exact ⟨σ ⟨"esk",.fresh⟩,fire.sorted ⟨"esk",.fresh⟩,Msg.cls_eq_iff.mp (Option.some.inj data).symm⟩

#tamarin_check_axioms Esk_fresh_name_proof

end GDH_executable2_executable3_executable4_executable5_secure
