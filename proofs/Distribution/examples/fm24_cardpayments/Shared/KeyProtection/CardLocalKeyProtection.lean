import Distribution.examples.fm24_cardpayments.Shared.KeyProtection.CardLocalPointFlow

namespace C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication.Point
open Tamarin.Semantics Exposure ConstructorOccurrence IssuerSafety
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

structure Protection (ex : Exe) where
  tags : Tags
  cardIndex : Nat
  cardSubst : GS
  cardFire : Fire ex cardIndex R[13] cardSubst
  cardValue : F cardSubst "dC" = .fresh tags.card
  cardQuiet : ¬ Seen ex "Compromise" [cls (F cardSubst "PAN")]
  terminalIndex : Nat
  terminalSubst : GS
  terminalFire : Fire ex terminalIndex R[14] terminalSubst
  terminalValue : F terminalSubst "dT" = .fresh tags.terminal
  terminalQuiet : ¬ Seen ex "Compromise" [cls (Pub terminalSubst "Terminal")]

private theorem allocation {ex i r σ tag} (valid : Valid ex) (fire : Fire ex i r σ) (v : Var)
    (fr : (⟨"Fr",false,[.var v]⟩ : Fact TheoryTerm) ∈ r.premises) (value : σ v = .fresh tag)
    (out : Fact TheoryTerm) (mem : out ∈ r.conclusions) : Execution.AllocatedWith ex out.name (cls (.fresh tag)) := by
  have used : row "Fr" [cls (σ v)] ∈ (r.inst E σ).premises := List.mem_map_of_mem (f := Fact.inst E σ) fr
  exact (fire.allocatedWith_iff valid cleanFresh (value ▸ used) _).mpr ⟨out,mem,rfl⟩

private theorem cardAllocation {ex} (valid : Valid ex) (c : Protection ex) :
    Execution.AllocatedWith ex "ECCPrivKeyCard" (cls (.fresh c.tags.card)) :=
  allocation valid c.cardFire ⟨"dC",.fresh⟩ (List.getElem_mem (l := R[13].premises) (n := 5) (by decide)) c.cardValue R[13].conclusions[1] (List.getElem_mem ..)

private theorem terminalAllocation {ex} (valid : Valid ex) (c : Protection ex) :
    Execution.AllocatedWith ex "Terminal_May_Compromise" (cls (.fresh c.tags.terminal)) :=
  allocation valid c.terminalFire ⟨"dT",.fresh⟩ (.head _) c.terminalValue R[14].conclusions[2] (List.getElem_mem ..)

private theorem distinct {ex i r σ name tag} (valid : Valid ex) (used : Execution.AllocatedWith ex name (cls (.fresh tag)))
    (f : Fire ex i r σ) (v : Var) (fr : (⟨"Fr",false,[.var v]⟩ : Fact TheoryTerm) ∈ r.premises)
    (absent : r.conclusions.all (·.name != name) = true) {n : FV} (value : σ v = .fresh n) : n ≠ tag := by
  rintro rfl
  have slot : row "Fr" [cls (σ v)] ∈ (r.inst E σ).premises := List.mem_map_of_mem (f := Fact.inst E σ) fr
  obtain ⟨q,hq,same⟩ := (f.allocatedWith_iff valid cleanFresh (value ▸ slot) _).mp used
  exact bne_iff_ne.mp (List.all_eq_true.mp absent q hq) same

theorem Protection.weights {ex} (c : Protection ex) (valid : Valid ex) :
    weight c.tags (cls (F c.cardSubst "dC")) = (true,false) ∧ weight c.tags (cls (F c.terminalSubst "dT")) = (false,true) := by
  have diff := distinct valid (terminalAllocation valid c) c.cardFire ⟨"dC",.fresh⟩ (List.getElem_mem (l := R[13].premises) (n := 5) (by decide))
    (by decide +kernel) c.cardValue
  rw [c.cardValue,c.terminalValue]
  change (decide (c.tags.card = c.tags.card),decide (c.tags.card = c.tags.terminal)) = _ ∧
    (decide (c.tags.terminal = c.tags.card),decide (c.tags.terminal = c.tags.terminal)) = _
  simp [diff,Ne.symm diff]

theorem Protection.clearWeight {ex i r σ} (c : Protection ex) (valid : Valid ex) (fire : Fire ex i r σ)
    (p : Fact TheoryTerm) (mem : p ∈ r.premises) {x : C} (arg : x ∈ select credentialFields (p.inst E σ)) (path : List Bool) :
    (Exposure.model c.tags.card).onClass (Exposure.respects (E := E) (by decide +kernel) _) x path = false ∧
    (Exposure.model c.tags.terminal).onClass (Exposure.respects (E := E) (by decide +kernel) _) x path = false :=
  ⟨congrFun ((cardCredential c.cardFire).safePremise valid c.cardQuiet (congrArg cls c.cardValue) fire p mem x arg) path,
   congrFun ((terminalCredential c.terminalFire).safePremise valid c.terminalQuiet (congrArg cls c.terminalValue) fire p mem x arg) path⟩

private theorem shareClear {s : Tags} {n : FV} (other : n ≠ s.card ∨ n ≠ s.terminal) :
    Safe s (cls (dh generator (.fresh n))) := by
  funext p
  change decide (add neutral (decide (n = s.card),decide (n = s.terminal)) = both) = false
  rcases other with h | h <;> simp [h,neutral,both,add]

private theorem blindedClear {s : Tags} {n : FV} {x : M}
    (blind : n ≠ s.card ∧ n ≠ s.terminal) (cardOnly : (weight s (cls x)).2 = false) :
    Safe s (cls (dh (dh generator (.fresh n)) x)) := by
  funext p
  change decide (add (add neutral (weight s (((model s).eval x).1))) (decide (n = s.card),decide (n = s.terminal)) = both) = false
  rw [message]
  simp [add,neutral,both,blind.1,blind.2,cardOnly]

private theorem powerClear {s : Tags} {base exponent : M} (publicBase : Safe s (cls base))
    (zero : weight s (cls exponent) = neutral) : Safe s (cls (dh base exponent)) := by
  funext p
  change ((model s).eval base).2 p (add neutral (weight s (((model s).eval exponent).1))) = false
  rw [message,zero]
  exact congrFun publicBase p

private abbrev cardPoint : ConstructorOccurrence.Site := .application [.app "g" [],.var ⟨"dC",.fresh⟩]
private abbrev terminalPoint : ConstructorOccurrence.Site := .application [.app "g" [],.var ⟨"dT",.fresh⟩]
private abbrev blindPoint : ConstructorOccurrence.Site := .application [.app "exp" [.app "g" [],.var ⟨"r",.fresh⟩],.var ⟨"dC",.msg⟩]
private abbrev publicPoint : ConstructorOccurrence.Site := .application [.var ⟨"x1",.msg⟩,.var ⟨"x2",.msg⟩]

private theorem registeredPoint {ex j σ} (c : Protection ex) (valid : Valid ex) (issue : Fire ex j R[13] σ) :
    (weight c.tags (cls (F σ "dC"))).2 = false := by
  obtain ⟨n,value⟩ := issue.sorted ⟨"dC",.fresh⟩
  have diff := distinct valid (terminalAllocation valid c) issue ⟨"dC",.fresh⟩
    (List.getElem_mem (l := R[13].premises) (n := 5) (by decide)) (by decide +kernel) value
  change F σ "dC" = .fresh n at value
  rw [value]; exact decide_eq_false diff

private theorem pointStep {ex i r σ} (c : Protection ex) (valid : Valid ex) (fire : Fire ex i r σ)
    (pre : ∀ p ∈ r.premises, ClearFact c.tags (p.inst E σ)) (a : Site) (mem : (r,a) ∈ Point.obligations) :
    siteValue c.tags σ a = clear := by
  change (r,a) ∈ [(R[13],cardPoint),(R[13],cardPoint),(R[14],terminalPoint),(R[15],blindPoint),(R[58],publicPoint)] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with h | h | h | h | h
  all_goals obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  case inl | inr.inl =>
    obtain ⟨n,value⟩ := fire.sorted ⟨"dC",.fresh⟩
    have diff := distinct valid (terminalAllocation valid c) fire ⟨"dC",.fresh⟩
      (List.getElem_mem (l := R[13].premises) (n := 5) (by decide)) (by decide +kernel) value
    change F σ "dC" = .fresh n at value
    change Safe c.tags (cls (dh generator (F σ "dC")))
    rw [value]; exact shareClear (Or.inr diff)
  · obtain ⟨n,value⟩ := fire.sorted ⟨"dT",.fresh⟩
    have diff := distinct valid (cardAllocation valid c) fire ⟨"dT",.fresh⟩ (.head _) (by decide +kernel) value
    change F σ "dT" = .fresh n at value
    change Safe c.tags (cls (dh generator (F σ "dT")))
    rw [value]; exact shareClear (Or.inl diff)
  · obtain ⟨n,value⟩ := fire.sorted ⟨"r",.fresh⟩
    have fr : (⟨"Fr",false,[.var ⟨"r",.fresh⟩]⟩ : Fact TheoryTerm) ∈ R[15].premises := by decide +kernel
    have a := distinct valid (cardAllocation valid c) fire _ fr (by decide +kernel) value
    have b := distinct valid (terminalAllocation valid c) fire _ fr (by decide +kernel) value
    obtain ⟨ep,found,τ,_,_,issue,eq⟩ := fire.origin valid R[15].premises[5] (List.getElem_mem ..)
    change ep ∈ [(R[13],R[13].conclusions[1])] at found
    obtain rfl := List.mem_singleton.mp found
    have dc : cls (F τ "dC") = cls (V σ "dC") := (List.cons.inj (List.cons.inj (congrArg Fact.args eq)).2).1
    change F σ "r" = .fresh n at value
    change Safe c.tags (cls (dh (dh generator (F σ "r")) (V σ "dC")))
    rw [value]; exact blindedClear ⟨a,b⟩ (dc ▸ registeredPoint c valid issue)
  · have w := c.clearWeight valid fire R[58].premises[1] (List.getElem_mem ..) (x := cls (V σ "x2")) (.head _) []
    exact powerClear (pre R[58].premises[0] (.head _) _ (.head _)) (Prod.ext w.1 w.2)

/-- A network participant cannot supply a key marked by both protected
exponents. This includes keys supplied to the public MAC constructor. -/
theorem Protection.publicInput {ex i r σ} (c : Protection ex) (valid : Valid ex) (fire : Fire ex i r σ)
    (p : Fact TheoryTerm) (mem : p ∈ r.premises) (name : p.name = "K") {key : C}
    (arg : (p.inst E σ).args[0]? = some key) : Safe c.tags key := by
  apply publicPremise valid (fun f => pointStep c valid f) fire p mem key
  change key ∈ ((fields.lookup p.name).getD []).filterMap _
  rw [name,show fields.lookup "K" = some [0] by decide +kernel]
  exact List.mem_filterMap.mpr ⟨0,.head _,arg⟩

end C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication.Point
