import Distribution.examples.features.auto_sources.tamarin_repo.sapic.statVerifLeftRight.Shared.StatDeviceWrites

namespace StatVerif_Security_Device.Device
open Tamarin.Semantics CausalPredecessor
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {ex : X} {s a b : C} {u w : Rat} (valid : Valid ex) (adm : Admits ex)
include valid adm

theorem classify (h : Ins ex s a w) :
    (∃ i σ, Fire ex i R[5] σ ∧ w = time i ∧ q σ "s" = s ∧ cls (lit "init") = a) ∨
    (Section ex s a w ∧ a ≠ cls (lit "init")) := by
  obtain ⟨ep,found,σ,i,f,rfl,eq⟩ := Execution.fired_of_action (T := T) valid h
  change ep ∈ [(R[5],R[5].actions[0]),(R[22],R[22].actions[0]),(R[28],R[28].actions[0])] at found
  have data := congrArg (fun z : F => z.args) eq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl | rfl | rfl
  · exact Or.inl ⟨i,σ,f,rfl,(List.cons.inj data).1,(List.cons.inj (List.cons.inj data).2).1⟩
  · change [q σ "s",q σ "req"] = [s,a] at data
    simp only [List.cons.injEq,and_true] at data
    obtain ⟨rfl,rfl⟩ := data
    obtain ⟨sec,eq⟩ := stage22 valid adm f
    exact Or.inr ⟨sec,fun h => not_init false (eq.symm.trans h)⟩
  · change [q σ "s",q σ "req"] = [s,a] at data
    simp only [List.cons.injEq,and_true] at data
    obtain ⟨rfl,rfl⟩ := data
    obtain ⟨sec,eq⟩ := stage28 valid adm f
    exact Or.inr ⟨sec,fun h => not_init true (eq.symm.trans h)⟩

theorem init_unique (h : Ins ex s (cls (lit "init")) u) (k : Ins ex s (cls (lit "init")) w) :
    u = w := by
  obtain ⟨i,σ,f,rfl,hs,_⟩ := (classify valid adm h).resolve_right (fun x => x.2 rfl)
  obtain ⟨j,τ,g,rfl,ht,_⟩ := (classify valid adm k).resolve_right (fun x => x.2 rfl)
  exact congrArg time (initial_unique valid f g (hs.trans ht.symm))

theorem below_unlock {p l : C} (h : Occ ex "Unlock_10" [p,l,s] u) :
    ∃ b w, w < u ∧ Ins ex s (cls (side b)) w := by
  obtain ⟨ep,found,σ,i,f,rfl,eq⟩ := Execution.fired_of_action (T := T) valid h
  change ep ∈ [(R[23],R[23].actions[1]),(R[29],R[29].actions[1])] at found
  have data := congrArg (fun z : F => z.args[2]?) eq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl | rfl
  · obtain ⟨j,τ,lt,g,same⟩ := prev valid f R[23].premises[0] (.head _) R[22] R[22].conclusions[0] rfl
    have hs : q τ "s" = q σ "s" := Option.some.inj (congrArg (·[2]?) same)
    have tag : q τ "req" = cls (side false) := (stage22 valid adm g).2
    refine ⟨false,time j,earlier lt,?_⟩
    rw [← hs.trans (Option.some.inj data),← tag]
    exact (g.firingAt valid).action R[22].actions[0] (.head _)
  · obtain ⟨j,τ,lt,g,same⟩ := prev valid f R[29].premises[0] (.head _) R[28] R[28].conclusions[0] rfl
    have hs : q τ "s" = q σ "s" := Option.some.inj (congrArg (·[2]?) same)
    have tag : q τ "req" = cls (side true) := (stage28 valid adm g).2
    refine ⟨true,time j,earlier lt,?_⟩
    rw [← hs.trans (Option.some.inj data),← tag]
    exact (g.firingAt valid).action R[28].actions[0] (.head _)

theorem no_later {i j : Nat} {σ τ : S} {t : Rat}
    (f : Fire ex i R[13] σ) (g : Fire ex j R[13] τ)
    (s1 : q σ "s" = s) (s2 : q τ "s" = s) (before : i < j)
    (lt : time j < t) (read : ReadInit ex s t) : False := by
  let p := σ ⟨"10",.pub⟩
  let pp := τ ⟨"10",.pub⟩
  let x := v σ "s"
  let l := σ ⟨"lock10",.fresh⟩
  let lp := τ ⟨"lock10",.fresh⟩
  have hp : p.Built T.sig := by
    obtain ⟨n,h⟩ := f.sorted ⟨"10",.pub⟩
    unfold p
    rw [h]
    exact .pub n
  have hpp : pp.Built T.sig := by
    obtain ⟨n,h⟩ := g.sorted ⟨"10",.pub⟩
    unfold pp
    rw [h]
    exact .pub n
  have hl : l.Built T.sig := by
    obtain ⟨n,h⟩ := f.sorted ⟨"lock10",.fresh⟩
    unfold l
    rw [h]
    exact .fresh n
  have hlp : lp.Built T.sig := by
    obtain ⟨n,h⟩ := g.sorted ⟨"lock10",.fresh⟩
    unfold lp
    rw [h]
    exact .fresh n
  have second : Occ ex "Lock" [cls pp,cls lp,q τ "s"] (time j) :=
    (g.firingAt valid).action R[13].actions[0] (.head _)
  rw [s2,← s1] at second
  have h := adm T.restrictions[5] (List.getElem_mem ..) env sorted p hp pp hpp l hl
    x (f.sorted ⟨"s",.msg⟩) lp hlp (time i) (time j)
    ⟨(f.firingAt valid).action R[13].actions[1] (.tail _ (.head _)),second⟩
  have order := earlier before
  rcases h with ⟨_,u,unlock,_,uj,_⟩ | rev | same
  · have event : Occ ex "Unlock_10" [cls p,cls l,q σ "s"] u := unlock
    rw [s1] at event
    obtain ⟨b,w,wu,ins⟩ := below_unlock valid adm event
    have sectionW := ((classify valid adm ins).resolve_left (by
      rintro ⟨_,_,_,_,_,eq⟩
      exact not_init b eq.symm)).1
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,rw',u0,init0,ur,_⟩ := sectionW
    obtain ⟨u1,init1,_,last⟩ := read
    obtain rfl := init_unique valid adm init0 init1
    have uw := Std.lt_trans ur rw'
    have wt := Std.lt_trans wu (Std.lt_trans uj lt)
    rcases last w (side b) (side_built b) ins with old | same | later
    · exact Std.ne_of_lt (Std.lt_trans uw old) rfl
    · exact (Std.ne_of_lt uw) same.symm
    · exact Std.ne_of_lt (Std.lt_trans wt later) rfl
  · exact Std.ne_of_lt (Std.lt_trans order rev) rfl
  · exact (Std.ne_of_lt order) same

theorem only_one (left : Ins ex s (cls (side false)) u) (right : Ins ex s (cls (side true)) w) : False := by
  have write {b t} (h : Ins ex s (cls (side b)) t) : Section ex s (cls (side b)) t :=
    ((classify valid adm h).resolve_left (by rintro ⟨_,_,_,_,_,eq⟩; exact not_init b eq.symm)).1
  obtain ⟨i,k,σ,ρ,t,f,in1,s1,l1,r1,first,_,read1⟩ := write left
  obtain ⟨j,m,τ,υ,z,g,in2,s2,l2,r2,second,_,read2⟩ := write right
  rcases Nat.lt_trichotomy i j with ij | same | ji
  · exact no_later valid adm f g s1 s2 ij second read2
  · subst j
    have eq := f.same.symm.trans g.same
    have data := (List.cons.inj (congrArg GroundRuleInstance.conclusions eq)).1
    have locks : lock σ = lock τ := Option.some.inj (congrArg (fun a : F => a.args[0]?) data)
    have req := request_of_lock valid in1 in2 (l1.symm.trans (locks.trans l2))
    exact left_right (r1.symm.trans (req.trans r2))
  · exact no_later valid adm g f s2 s1 ji first read1

end StatVerif_Security_Device.Device
