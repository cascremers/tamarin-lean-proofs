import Distribution.examples.sp14.GDH.Variants.executable2_executable3_executable4_executable5_secure.Theory
import Distribution.examples.sp14.GDH.Variants.executable2_executable3_executable4_executable5_secure.GDHRun

namespace GDH_executable2_executable3_executable4_executable5_secure
open Tamarin.Semantics GroundExecution Run

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def party (i : Nat) : V := .pub (actor i)

private def accepts (i : Nat) := [gid.term, (party i).term, (idx i).term, key.term]

private theorem distinct (i j : Nat) (hne : size (party i).term ≠ size (party j).term) :
    ¬ EqE E (party i).term (party j).term := fun e => hne (size_eq e)

private theorem accepted1 :
    tr.actionOccursAt ⟨"Accept", false, (accepts 1).map cls⟩ ((168+1 : Nat) : Rat) :=
  hasAction_sound (rep := rep) (as := steps) (i := 168) (args := accepts 1) (by decide +kernel)

private theorem accepted2 :
    tr.actionOccursAt ⟨"Accept", false, (accepts 2).map cls⟩ ((172+1 : Nat) : Rat) :=
  hasAction_sound (rep := rep) (as := steps) (i := 172) (args := accepts 2) (by decide +kernel)

private theorem accepted3 :
    tr.actionOccursAt ⟨"Accept", false, (accepts 3).map cls⟩ ((176+1 : Nat) : Rat) :=
  hasAction_sound (rep := rep) (as := steps) (i := 176) (args := accepts 3) (by decide +kernel)

private theorem accepted4 :
    tr.actionOccursAt ⟨"Accept", false, (accepts 4).map cls⟩ ((180+1 : Nat) : Rat) :=
  hasAction_sound (rep := rep) (as := steps) (i := 180) (args := accepts 4) (by decide +kernel)

private theorem accepted5 :
    tr.actionOccursAt ⟨"Accept", false, (accepts 5).map cls⟩ ((184+1 : Nat) : Rat) :=
  hasAction_sound (rep := rep) (as := steps) (i := 184) (args := accepts 5) (by decide +kernel)

theorem key_reachable_2_proof : key_reachable_2 := by
  refine ⟨tr, admissible, ?_⟩
  intro θ _
  exact ⟨gid.term, gid.built,
    (party 1).term, (party 1).built,
    (party 2).term, (party 2).built,
    key.term, key.built, ↑(168+1 : Nat), ↑(172+1 : Nat),
    accepted1, accepted2,
    distinct 1 2 (by decide)⟩

#tamarin_check_axioms key_reachable_2_proof

theorem key_reachable_3_proof : key_reachable_3 := by
  refine ⟨tr, admissible, ?_⟩
  intro θ _
  exact ⟨gid.term, gid.built,
    (party 1).term, (party 1).built,
    (party 2).term, (party 2).built,
    (party 3).term, (party 3).built,
    key.term, key.built, ↑(168+1 : Nat), ↑(172+1 : Nat), ↑(176+1 : Nat),
    accepted1, accepted2, accepted3,
    distinct 1 2 (by decide),
    distinct 1 3 (by decide),
    distinct 2 3 (by decide)⟩

#tamarin_check_axioms key_reachable_3_proof

theorem key_reachable_4_proof : key_reachable_4 := by
  refine ⟨tr, admissible, ?_⟩
  intro θ _
  exact ⟨gid.term, gid.built,
    (party 1).term, (party 1).built,
    (party 2).term, (party 2).built,
    (party 3).term, (party 3).built,
    (party 4).term, (party 4).built,
    key.term, key.built, ↑(168+1 : Nat), ↑(172+1 : Nat), ↑(176+1 : Nat), ↑(180+1 : Nat),
    accepted1, accepted2, accepted3, accepted4,
    distinct 1 2 (by decide),
    distinct 1 3 (by decide),
    distinct 1 4 (by decide),
    distinct 2 3 (by decide),
    distinct 2 4 (by decide),
    distinct 3 4 (by decide)⟩

#tamarin_check_axioms key_reachable_4_proof

theorem key_reachable_5_proof : key_reachable_5 := by
  refine ⟨tr, admissible, ?_⟩
  intro θ _
  exact ⟨gid.term, gid.built,
    (party 1).term, (party 1).built,
    (party 2).term, (party 2).built,
    (party 3).term, (party 3).built,
    (party 4).term, (party 4).built,
    (party 5).term, (party 5).built,
    key.term, key.built, ↑(168+1 : Nat), ↑(172+1 : Nat), ↑(176+1 : Nat), ↑(180+1 : Nat), ↑(184+1 : Nat),
    accepted1, accepted2, accepted3, accepted4, accepted5,
    distinct 1 2 (by decide),
    distinct 1 3 (by decide),
    distinct 1 4 (by decide),
    distinct 1 5 (by decide),
    distinct 2 3 (by decide),
    distinct 2 4 (by decide),
    distinct 2 5 (by decide),
    distinct 3 4 (by decide),
    distinct 3 5 (by decide),
    distinct 4 5 (by decide)⟩

#tamarin_check_axioms key_reachable_5_proof

end GDH_executable2_executable3_executable4_executable5_secure
