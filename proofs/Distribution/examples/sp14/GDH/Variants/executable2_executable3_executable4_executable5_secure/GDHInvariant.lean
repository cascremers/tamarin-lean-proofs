import Distribution.examples.sp14.GDH.Variants.executable2_executable3_executable4_executable5_secure.GDHAlgebra

namespace GDH_executable2_executable3_executable4_executable5_secure.Invariant
open Tamarin.Semantics Run Algebra

noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

abbrev Tr := Trace FV PV E
abbrev S := GSubst FV PV

def group (σ : S) := cls (σ ⟨"gid",.pub⟩)
def arg (σ : S) (s : String) := cls (σ ⟨s,.msg⟩)
def secret (σ : S) := cls (σ ⟨"esk",.fresh⟩)

/-- Each recorded factor comes from a participant's own start rule. -/
def Started (tr : Tr) (g i x : Q) : Prop :=
  ∃ t σ, FiringAt T tr t R[2] σ ∧ g = group σ ∧ i = arg σ "i" ∧ x = secret σ

variable {tr : Tr} {g i j r x y e : Q}

theorem Started.degree_eq (s : Started tr g i x) : degree x = 1 := by
  obtain ⟨t,σ,h,_,_,rfl⟩ := s
  obtain ⟨n,hn⟩ := h.sorted ⟨"esk",.fresh⟩
  unfold secret
  rw [hn]
  rfl

theorem Started.event (s : Started tr g i x) :
    ∃ (t : Rat) (u : M), u.Built T.sig ∧ tr.actionOccursAt ⟨"Esk",false,[g,i,cls u]⟩ t ∧ cls u = x := by
  obtain ⟨t,σ,h,rfl,rfl,rfl⟩ := s
  obtain ⟨n,hn⟩ := h.sorted ⟨"esk",.fresh⟩
  exact ⟨t, σ ⟨"esk",.fresh⟩, by rw [hn]; exact .fresh _,
    h.action R[2].actions[3] (List.getElem_mem ..), rfl⟩

theorem Started.unique (adm : T.IsAdmissibleTrace tr)
    (s : Started tr g i x) (t : Started tr g i y) : x = y := by
  obtain ⟨p,σ,f,rfl,rfl,rfl⟩ := s
  obtain ⟨q,τ,h,hg,hi,rfl⟩ := t
  let a := σ ⟨"gid",.pub⟩
  let b := σ ⟨"i",.msg⟩
  let m : M := .app "pair" [a,b]
  have built : m.Built T.sig := by
    refine .app _ _ rfl ?_
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl
    · obtain ⟨v,hv⟩ := f.sorted ⟨"gid",.pub⟩
      change a = .pub v at hv
      rw [hv]
      exact .pub _
    · exact f.sorted ⟨"i",.msg⟩
  have act := h.action R[2].actions[0] (List.getElem_mem ..)
  change tr.actionOccursAt ⟨"Uniq",false,[cls (.app "pair" [τ ⟨"gid",.pub⟩,τ ⟨"i",.msg⟩])]⟩ q at act
  have pair_eq : cls m = cls (.app "pair" [τ ⟨"gid",.pub⟩,τ ⟨"i",.msg⟩]) :=
    pairClassCong hg hi
  rw [← pair_eq] at act
  let θ : Valuation FV PV := ⟨σ,fun _ => 0⟩
  have same : p = q := adm.2 T.restrictions[0] (List.getElem_mem ..) θ f.sorted
    m built p q ⟨f.action R[2].actions[0] (List.getElem_mem ..), act⟩
  subst q
  have seen := h.action R[2].actions[3] (List.getElem_mem ..)
  have mem := f.actionsAt seen
  change (⟨"Esk",false,[group τ,arg τ "i",secret τ]⟩ : F) ∈
    [R[2].actions[0].inst E σ,R[2].actions[1].inst E σ,R[2].actions[2].inst E σ,
     ⟨"Esk",false,[group σ,arg σ "i",secret σ]⟩] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with eq | eq | eq | eq
  · have bad : "Esk" = "Uniq" := congrArg Fact.name eq
    contradiction
  · have bad : "Esk" = "Uniq" := congrArg Fact.name eq
    contradiction
  · have bad : "Esk" = "Less" := congrArg Fact.name eq
    contradiction
  · exact (Option.some.inj (congrArg (fun w : F => w.args[2]?) eq)).symm

/-- At position n+1 the full exponent is the product of the first n secrets. -/
inductive Chain (tr : Tr) (g : Q) : Nat → Q → Prop where
  | start {x : Q} : Started tr g (round 0) x → Chain tr g 1 x
  | step {n : Nat} {x y : Q} : Chain tr g n x → Started tr g (round n) y → Chain tr g (n+1) (times x y)

theorem Chain.positive {n} (c : Chain tr g n e) : 0 < n := by cases c <;> omega

theorem Chain.weight {n} (c : Chain tr g n e) : degree e = (n : Int) := by
  induction c with
  | start s => exact s.degree_eq
  | step _ s ih => rw [degree_times, ih, s.degree_eq]; omega

theorem Chain.unique {n} (adm : T.IsAdmissibleTrace tr)
    (c : Chain tr g n x) (d : Chain tr g n y) : x = y := by
  induction c generalizing y with
  | start s =>
    cases d with
    | start t => exact s.unique adm t
    | step d _ => exact (Nat.lt_irrefl _ d.positive).elim
  | step c s ih =>
    cases d with
    | start _ => exact (Nat.lt_irrefl _ c.positive).elim
    | step d t => rw [ih d, s.unique adm t]

def Full (tr : Tr) (g r e : Q) : Prop := ∃ n, r = round n ∧ Chain tr g n e

/-- The excluded participant supplies exactly the missing factor. -/
def Partial (tr : Tr) (g r j e : Q) : Prop :=
  ∃ n x, r = round n ∧ Started tr g j x ∧ Chain tr g n (times e x) ∧ (n = 1 → j = round 0)

theorem Partial.initial (s : Started tr g (round 0) x) :
    Partial tr g (round 1) (round 0) one := by
  refine ⟨1,x,rfl,s,?_,fun _ => rfl⟩
  rw [times_comm,times_one]
  exact .start s

theorem Full.advance (h : Full tr g r e) (s : Started tr g r x) :
    Full tr g (next r) (times e x) ∧ Partial tr g (next r) r e := by
  obtain ⟨n,rfl,c⟩ := h
  exact ⟨⟨n+1,rfl,.step c s⟩, n+1,x,rfl,s,.step c s,by have := c.positive; omega⟩

theorem Partial.advance (h : Partial tr g r j e) (s : Started tr g r y) :
    Partial tr g (next r) j (times e y) := by
  obtain ⟨n,x,rfl,t,c,_⟩ := h
  refine ⟨n+1,x,rfl,t,?_,by have := c.positive; omega⟩
  rw [← times_assoc,times_comm y x,times_assoc]
  exact .step c s

def keyTag : Q := cls (.pub "KeyFor".toUTF8)
def roundTag : Q := cls (.pub "RoundKey".toUTF8)
def keyBody (g r j e : Q) :=
  pairQ g (pairQ r (pairQ keyTag (pairQ j (power e))))
def roundBody (g r e : Q) :=
  pairQ g (pairQ r (pairQ roundTag (power e)))

theorem tags : keyTag ≠ roundTag := by
  intro eq
  have bad : 6 = 8 := size_eq (Msg.cls_eq_iff.mp eq)
  contradiction

def Output (tr : Tr) (body : Q) : Prop :=
  (∃ g r j e, body = keyBody g r j e ∧ Partial tr g r j e) ∨
  (∃ g r e, body = roundBody g r e ∧ Full tr g r e)

theorem Output.key (h : Output tr (keyBody g r j e)) : Partial tr g r j e := by
  rcases h with ⟨g',r',j',e',eq,p⟩ | ⟨g',r',e',eq,_⟩
  · obtain ⟨rfl,h⟩ := parts eq
    obtain ⟨rfl,h2⟩ := parts h
    obtain ⟨rfl,h3⟩ := parts (parts h2).2
    exact power_inj h3 ▸ p
  · exact (tags (parts (parts (parts eq).2).2).1).elim

theorem Output.full (h : Output tr (roundBody g r e)) : Full tr g r e := by
  rcases h with ⟨g',r',j',e',eq,_⟩ | ⟨g',r',e',eq,p⟩
  · exact (tags (parts (parts (parts eq).2).2).1.symm).elim
  · obtain ⟨rfl,h⟩ := parts eq
    obtain ⟨rfl,h2⟩ := parts h
    exact power_inj (parts h2).2 ▸ p

end
end GDH_executable2_executable3_executable4_executable5_secure.Invariant
