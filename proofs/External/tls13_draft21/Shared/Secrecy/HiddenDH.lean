import External.tls13_draft21.Shared.Secrecy.Weights

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace TLS13Draft21.HiddenDH
open Tamarin.Semantics Marks Credentials OpaqueFlow Weights
open DHProjection (clear_iff)
open DHObservation (Public)
open Transcript (enc arg)

def Protected (ex : Exe) (x : Q) :=
  (∃ id owner, Execution.AllocatedWithAction ex x (row "DH" [id,owner,x])) ∧
  ∀ id actor t, ¬ ex.trace.actionOccursAt (row "RevDHExp" [id,actor,x]) t

noncomputable def sel (ex : Exe) (n : FV) : Bool := by
  classical
  exact decide (Protected ex (cls (.fresh n)))

def fr (x : TheoryTerm) : Fact TheoryTerm := ⟨"Fr",false,[x]⟩
def separate (r : Rule) (z : Var) (a : Fact TheoryTerm) :=
  a.name != "DH" || decide ([fr (.var z),fr (arg a 2)].Sublist r.premises) ||
    decide ([fr (arg a 2),fr (.var z)].Sublist r.premises)
def allowed (r : Rule) (z : Var) :=
  z.sort == .fresh && ((r.premises.contains (fr (.var z)) && r.actions.all (separate r z)) ||
    r.actions.any (fun a => a == ⟨"RevDHExp",false,[arg a 0,arg a 1,.var z]⟩))

def available (r : Rule) : TheoryTerm → Bool
  | .pub _ => true
  | .var z => z.sort == .pub || (OpaqueFlow.inputs fields columns r).contains (.variable z)
  | _ => false
def share (f : FunctionSymbolName) : List TheoryTerm → Bool
  | [.var a,.var b] => f.text == "exp" && a.sort == .pub && b.sort == .fresh
  | _ => false
def check (ep : Rule × SealedExposure.Atom) :=
  match ep.2 with
  | .variable z => allowed ep.1 z
  | .box f xs => share f xs || ((shape f).isNone && xs.all (available ep.1))

structure Layout (T : Theory) : Prop where
  clean : (theory T).protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true
  checked : (exceptions fields columns (allRules T)).all check = true

variable {T : Theory} {ex : Exe} (layout : Layout T) (valid : Valid T ex)
    {i : Nat} {r : Rule} {σ : Sub}

include layout valid in
private theorem freshSlot (fire : Fired T ex i r σ) {z : Var} (ok : allowed r z = true) :
    (observer (sel ex)).value σ (.variable z) = Exposure.clear := by
  simp only [allowed,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,List.contains_iff_mem,
    List.all_eq_true,List.any_eq_true] at ok
  obtain ⟨sort,reason⟩ := ok
  have allocated := fire.sorted z
  rw [sort] at allocated
  obtain ⟨n,hn⟩ := allocated
  have safe : ¬ Protected ex (cls (σ z)) := by
    rintro ⟨⟨id,actor,site⟩,no⟩
    rcases reason with ⟨slot,other⟩ | ⟨a,mem,eq⟩
    · have atSite := (fire.allocation_action valid layout.clean _ (List.mem_map_of_mem
        (f := Fact.inst E σ) slot) _).mp site
      obtain ⟨a,mem,eq⟩ := List.mem_map.mp atSite
      have tag : a.name = "DH" := congrArg Fact.name eq
      have same : enc σ (arg a 2) = cls (σ z) := by
        rw [← Transcript.atField,eq]
        rfl
      have split := other a mem
      simp only [separate,tag,bne_self_eq_false,Bool.false_or,Bool.or_eq_true,decide_eq_true_eq] at split
      rcases split with h | h
      · exact (fire.firingAt valid).distinctFreshPremises layout.clean (h.map (Fact.inst E σ)) same.symm
      · exact (fire.firingAt valid).distinctFreshPremises layout.clean (h.map (Fact.inst E σ)) same
    · have seen := (fire.firingAt valid).action a mem
      rw [eq] at seen
      exact no (enc σ (arg a 0)) (enc σ (arg a 1)) _ seen
  change DHProjection.visible (view (sel ex) (cls (σ z))) = Exposure.clear
  rw [hn] at safe ⊢
  have off : sel ex n = false := by classical simp [sel,safe]
  apply (clear_iff _).mpr
  change Public (DHObservation.atom (sel ex n))
  rw [off]
  exact DHObservation.atomPublic

private theorem publicArg (sorted : σ.RespectsSorts sig)
    (pre : ∀ p ∈ r.premises, Safe (observer (sel ex)) columns (p.inst E σ))
    (x : TheoryTerm) (ok : available r x = true) : Public (view (sel ex) (enc σ x)) := by
  cases x with
  | fresh v => cases v
  | pub => exact DHObservation.namePublic
  | app => contradiction
  | var z =>
    simp only [available,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at ok
    rcases ok with pub | input
    · have dom := sorted z
      rw [pub] at dom
      obtain ⟨b,hb⟩ := dom
      change Public (view (sel ex) (cls (σ z)))
      rw [hb]
      exact DHObservation.namePublic
    exact (clear_iff _).mp ((observer (sel ex)).input columns pre (.variable z) input)

private theorem publicShare (sorted : σ.RespectsSorts sig) (f : FunctionSymbolName) (xs : List TheoryTerm)
    (ok : share f xs = true) : Public (op f (xs.map (fun x => view (sel ex) (enc σ x)))) := by
  unfold share at ok
  split at ok
  · rename_i a b
    simp only [Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨name,aPub⟩,bFresh⟩ := ok
    have d := sorted a
    have e := sorted b
    rw [aPub] at d
    rw [bFresh] at e
    obtain ⟨base,hb⟩ := d
    obtain ⟨n,hn⟩ := e
    change Public (op f [view (sel ex) (cls (σ a)),view (sel ex) (cls (σ b))])
    rw [hb,hn]
    simp only [op,shape,name,group]
    exact DHObservation.sharePublic (sel ex n)
  · contradiction

include layout valid

theorem preservesKeys (fire : Fired T ex i r σ) (member : r ∈ allRules T)
    (pre : ∀ p ∈ r.premises, Safe (observer (sel ex)) columns (p.inst E σ)) :
    ∀ q ∈ r.conclusions, Safe (observer (sel ex)) columns (q.inst E σ) := by
  apply preserves (T := theory T) _ _ member fire.sorted _ pre
  · intro a ha
    have ok := List.all_eq_true.mp layout.checked _ ha
    cases a with
    | «variable» z => exact freshSlot layout valid fire ok
    | box f xs =>
      change (share f xs || ((shape f).isNone && xs.all (available r))) = true at ok
      apply (clear_iff _).mpr
      change Public (view (sel ex) (enc σ (.app f xs)))
      simp only [enc,Term.inst_app,application,List.map_map,Function.comp_def]
      simp only [Bool.or_eq_true,Bool.and_eq_true,Option.isNone_iff_eq_none,List.all_eq_true] at ok
      rcases ok with shared | ⟨ordinary,all⟩
      · exact publicShare fire.sorted f xs shared
      rw [op,ordinary]
      apply publicGroup
      intro x hx
      obtain ⟨t,mem,rfl⟩ := List.mem_map.mp hx
      exact publicArg fire.sorted pre _ (all t mem)
  · intro x nat
    cases nat <;> rfl

theorem safe (fire : Fired T ex i r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises) :
    Safe (observer (sel ex)) columns (p.inst E σ) := by
  induction i using Nat.strongRecOn generalizing r σ p with
  | ind i ih =>
    obtain ⟨ep,mem,τ,j,lt,made,eq⟩ := fire.origin valid p hp
    obtain ⟨r',hr,hc⟩ := List.mem_flatMap.mp mem
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hc
    rw [← eq]
    exact preservesKeys layout valid made hr (fun p' h => ih j lt made p' h) q (List.mem_filter.mp hq).1

theorem secret {u : Rat} {x y : FV} (hx : Protected ex (cls (.fresh x))) (hy : Protected ex (cls (.fresh y)))
    {base : PV} : ¬ Knowledge.Uses T ex u (pow (pow (cls (.pub base)) (cls (.fresh x))) (cls (.fresh y))) := by
  classical
  rintro ⟨j,r,σ,p,_,fire,mem,eq⟩
  have good := safe layout valid fire p mem
  rw [eq] at good
  exact privateProduct (sel ex) (x := x) (y := y) (by simp [sel,hx]) (by simp [sel,hy]) base
    ((clear_iff _).mp (good _ (.head _)))

#tamarin_check_axioms secret
end TLS13Draft21.HiddenDH
