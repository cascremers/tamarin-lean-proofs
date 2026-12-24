import Distribution.examples.sp14.GDH.Variants.executable2_executable3_executable4_executable5_secure.GDHInvariant

namespace GDH_executable2_executable3_executable4_executable5_secure.Invariant
open Tamarin.Semantics Run Algebra

noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

abbrev X := Execution FV PV E
variable {ex : X} (valid : ex.Valid T.sig T.protocolAndDeductionRules)

abbrev get (p : F) (i : Nat) := (p.args[i]?).getD one

include valid in
private theorem state {k r σ} (f : Execution.Fired T ex k r σ)
    (p : Fact TheoryTerm) (mem : p ∈ r.premises) (h : p.name = "Pstate") :
    Started ex.trace (get (p.inst E σ) 0) (get (p.inst E σ) 1) (get (p.inst E σ) 3) := by
  obtain ⟨ep,found,τ,j,_,step,eq⟩ := f.origin valid p mem
  rw [h] at found
  change ep ∈ [(R[2],R[2].conclusions[0])] at found
  obtain rfl := List.mem_singleton.mp found
  rw [← eq]
  exact ⟨_,τ,step.firingAt valid,rfl,rfl,rfl⟩

abbrev Atom (σ : S) (s : String) := σ ⟨s,.msg⟩
abbrev G (σ : S) := σ ⟨"gid",.pub⟩
abbrev K (σ : S) := σ ⟨"esk",.fresh⟩
abbrev Y (σ : S) := (.app "exp" [.pub "g".toUTF8, Atom σ "y"] : M)
abbrev YK (σ : S) := (.app "exp" [Y σ, K σ] : M)
abbrev keyMsg (g r j x : M) : M :=
  .app "pair" [g,.app "pair" [r,.app "pair" [.pub "KeyFor".toUTF8,.app "pair" [j,x]]]]
abbrev roundMsg (g r x : M) : M :=
  .app "pair" [g,.app "pair" [r,.app "pair" [.pub "RoundKey".toUTF8,x]]]
abbrev succ (r : M) : M := .app "union" [r,first.term]

private theorem key_eq (g r j x : M) : cls (keyMsg g r j x) =
    pairQ (cls g) (pairQ (cls r) (pairQ keyTag (pairQ (cls j) (cls x)))) := by
  unfold keyMsg keyTag
  simp only [pair_cls]

private theorem round_eq (g r x : M) : cls (roundMsg g r x) =
    pairQ (cls g) (pairQ (cls r) (pairQ roundTag (cls x))) := by
  unfold roundMsg roundTag
  simp only [pair_cls]

variable {tr : Tr}
private theorem readKey (σ : S)
    (h : Output tr (cls (keyMsg (G σ) (Atom σ "i") (Atom σ "j") (Y σ)))) :
    Partial tr (group σ) (arg σ "i") (arg σ "j") (arg σ "y") := by
  unfold Y at h
  rw [key_eq, power_cls] at h
  exact Output.key h

private theorem readRound (σ : S) (i : String)
    (h : Output tr (cls (roundMsg (G σ) (Atom σ i) (Y σ)))) :
    Full tr (group σ) (arg σ i) (arg σ "y") := by
  unfold Y at h
  rw [round_eq, power_cls] at h
  exact Output.full h

include valid in
/-- Follow the authenticated channel backwards. In each recursive case the
sending instance consumes its own authenticated input at an earlier index. -/
theorem prior {k r σ} (f : Execution.Fired T ex k r σ)
    (p : Fact TheoryTerm) (mem : p ∈ r.premises) (h : p.name = "AO") :
    Output ex.trace (get (p.inst E σ) 1) := by
  induction k using Nat.strongRecOn generalizing r σ p with
  | ind k ih =>
    obtain ⟨ep,found,τ,j,lt,step,eq⟩ := f.origin valid p mem
    rw [h] at found
    change ep ∈ [(R[3],R[3].conclusions[0]),(R[3],R[3].conclusions[1]),
      (R[4],R[4].conclusions[0]),(R[5],R[5].conclusions[0]),(R[5],R[5].conclusions[1])] at found
    rw [← eq]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at found
    rcases found with rfl | rfl | rfl | rfl | rfl
    · have s : Started ex.trace (group τ) (round 0) (secret τ) :=
        state valid step R[3].premises[1] (List.getElem_mem ..) rfl
      change Output _ (cls (keyMsg (G τ) (succ first.term) first.term (.pub "g".toUTF8)))
      unfold succ
      rw [key_eq, next_cls, pow_one]
      exact Or.inl ⟨group τ,round 1,round 0,one,rfl,Partial.initial s⟩
    · have s : Started ex.trace (group τ) (round 0) (secret τ) :=
        state valid step R[3].premises[1] (List.getElem_mem ..) rfl
      change Output _ (cls (roundMsg (G τ) (succ first.term) (.app "exp" [.pub "g".toUTF8,K τ])))
      unfold succ
      rw [round_eq, next_cls, power_cls]
      exact Or.inr ⟨group τ,round 1,secret τ,rfl,1,rfl,.start s⟩
    · have s : Started ex.trace (group τ) (arg τ "i") (secret τ) :=
        state valid step R[4].premises[1] (List.getElem_mem ..) rfl
      have part := readKey τ (ih j lt step R[4].premises[3] (List.getElem_mem ..) rfl)
      change Output _ (cls (keyMsg (G τ) (succ (Atom τ "i")) (Atom τ "j") (YK τ)))
      unfold succ YK Y
      rw [key_eq, next_cls, nested]
      exact Or.inl ⟨group τ,next (arg τ "i"),arg τ "j",times (arg τ "y") (secret τ),rfl,part.advance s⟩
    · have s : Started ex.trace (group τ) (arg τ "i") (secret τ) :=
        state valid step R[5].premises[1] (List.getElem_mem ..) rfl
      have full := readRound τ "i" (ih j lt step R[5].premises[4] (List.getElem_mem ..) rfl)
      change Output _ (cls (keyMsg (G τ) (succ (Atom τ "i")) (Atom τ "i") (Y τ)))
      unfold succ Y
      rw [key_eq, next_cls, power_cls]
      exact Or.inl ⟨group τ,next (arg τ "i"),arg τ "i",arg τ "y",rfl,(full.advance s).2⟩
    · have s : Started ex.trace (group τ) (arg τ "i") (secret τ) :=
        state valid step R[5].premises[1] (List.getElem_mem ..) rfl
      have full := readRound τ "i" (ih j lt step R[5].premises[4] (List.getElem_mem ..) rfl)
      change Output _ (cls (roundMsg (G τ) (succ (Atom τ "i")) (YK τ)))
      unfold succ YK Y
      rw [round_eq, next_cls, nested]
      exact Or.inr ⟨group τ,next (arg τ "i"),times (arg τ "y") (secret τ),rfl,(full.advance s).1⟩

variable {g r j e : Q} {t : Rat}

theorem key_event (adm : T.IsAdmissibleTrace tr)
    (event : tr.actionOccursAt ⟨"ExpKeyFor",false,[g,r,j,e]⟩ t) : Partial tr g r j e := by
  obtain ⟨ex,v,rfl⟩ := adm.1
  obtain ⟨ep,found,σ,i,f,_,eq⟩ := Execution.fired_of_action (T := T) v event
  change ep ∈ [(R[4],R[4].actions[2])] at found
  obtain rfl := List.mem_singleton.mp found
  have p := readKey σ (prior (ex := ex) v f R[4].premises[3] (List.getElem_mem ..) rfl)
  have he := congrArg (fun w : F => w.args) eq
  change [group σ,arg σ "i",arg σ "j",arg σ "y"] = [g,r,j,e] at he
  simp only [List.cons.injEq,and_true] at he
  obtain ⟨rfl,rfl,rfl,rfl⟩ := he
  exact p

theorem round_event (adm : T.IsAdmissibleTrace tr)
    (event : tr.actionOccursAt ⟨"ExpRoundKey",false,[g,r,e]⟩ t) : Full tr g r e := by
  obtain ⟨ex,v,rfl⟩ := adm.1
  obtain ⟨ep,found,σ,i,f,_,eq⟩ := Execution.fired_of_action (T := T) v event
  change ep ∈ [(R[5],R[5].actions[4]),(R[6],R[6].actions[4])] at found
  have he := congrArg (fun w : F => w.args) eq
  rcases List.mem_cons.mp found with h | h
  · subst ep
    change [group σ,arg σ "i",arg σ "y"] = [g,r,e] at he
    simp only [List.cons.injEq,and_true] at he
    obtain ⟨rfl,rfl,rfl⟩ := he
    exact readRound σ "i" (prior (ex := ex) v f R[5].premises[4] (List.getElem_mem ..) rfl)
  · obtain rfl := List.mem_singleton.mp h
    change [group σ,arg σ "k",arg σ "y"] = [g,r,e] at he
    simp only [List.cons.injEq,and_true] at he
    obtain ⟨rfl,rfl,rfl⟩ := he
    exact readRound σ "k" (prior (ex := ex) v f R[6].premises[4] (List.getElem_mem ..) rfl)

end
end GDH_executable2_executable3_executable4_executable5_secure.Invariant
