import TamarinDyLean.ProtocolProofs.ActionArguments
import Distribution.examples.sp14.GDH.Variants.executable2_executable3_executable4_executable5_secure.Theory
import TamarinDyLean.ProtocolProofs.FiringOrigin
import TamarinDyLean.Replay.Kernel

namespace GDH_executable2_executable3_executable4_executable5_secure
open Tamarin.Semantics

private abbrev T := GDH_executable2_executable3_executable4_executable5_secure.deep
private abbrev R := T.rules
private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) T.sig.equations

open CausalPredecessor
private abbrev E := T.sig.equations
private abbrev M := Msg FV PV
private def mul (x y : M) : M := .app "mult" [x,y]
private def inv (x : M) : M := .app "inv" [x]

private theorem factor (x n : M) : EqE E x (mul (mul x (inv n)) n) := by
  have commute : EqE E (mul (inv n) n) (mul n (inv n)) :=
    EqE.inst (List.getElem_mem (l := E) (n := 6) (by decide)) (fun i => if i = 0 then inv n else n)
  have cancel : EqE E (mul n (inv n)) (.app "one" []) :=
    EqE.inst (List.getElem_mem (l := E) (n := 10) (by decide)) (fun _ => n)
  have unit : EqE E (mul x (.app "one" [])) x :=
    EqE.inst (List.getElem_mem (l := E) (n := 9) (by decide)) (fun _ => x)
  have assoc : EqE E (mul x (mul (inv n) n)) (mul (mul x (inv n)) n) :=
    EqE.inst (List.getElem_mem (l := E) (n := 5) (by decide))
      (fun i => match i with | 0 => x | 1 => inv n | _ => n)
  exact (unit.symm.trans (.cong "mult" [x] [] (commute.trans cancel).symm)).trans assoc

theorem Exp_nonce_or_product2_proof : Exp_nonce_or_product2 := by
  intro tr adm θ _ time j _ x hx z _ gid _ event
  obtain ⟨t, xs, built, ⟨seen, eq⟩, _⟩ :=
    priorArguments T ⟨"Esk", false, some [0]⟩ ⟨"Exp", false, some [0]⟩
      [⟨"Pstate", true, some [0]⟩, ⟨"WaitAccept", false, some [0]⟩] 3
      (by decide +kernel) (by decide +kernel)
      (by intro enabled; first | contradiction | intro n; exact ⟨rfl, rfl⟩)
      adm.1 event (k := [cls gid]) rfl
  change some [cls (xs 0)] = some [cls gid] at eq
  change tr.actionOccursAt ⟨"Esk", false, [cls (xs 0), cls (xs 1), cls (xs 2)]⟩ t at seen
  rw [(List.cons.inj (Option.some.inj eq)).1] at seen
  obtain ⟨ep,he,σ,fire,eq⟩ := T.firing_of_action adm.1 seen
  change ep ∈ [(R[2],R[2].actions[3])] at he
  obtain rfl := List.mem_singleton.mp he
  have data := congrArg (fun f : GFact FV PV E => f.args[2]?) eq
  let n := σ ⟨"esk",.fresh⟩
  change some (cls n) = some (cls (xs 2)) at data
  rw [← Option.some.inj data] at seen
  have hn : n.Built T.sig := by
    obtain ⟨a, ha⟩ := fire.sorted ⟨"esk",.fresh⟩
    change n = .fresh a at ha
    rw [ha]
    exact .fresh a
  have hy : (mul x (inv n)).Built T.sig := by
    refine .app _ _ rfl ?_
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact hx
    · exact .app _ _ rfl (by simpa using hn)
  exact Or.inr ⟨t, n, fire.sorted ⟨"esk",.fresh⟩, xs 1, built 1, seen, mul x (inv n), hy, factor x n⟩

#tamarin_check_axioms Exp_nonce_or_product2_proof

end GDH_executable2_executable3_executable4_executable5_secure
