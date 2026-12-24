import Distribution.examples.accountability.Shared.WhoDunitSignatureTerms
import TamarinDyLean.ProtocolProofs.ActionArguments
import TamarinDyLean.ProtocolProofs.ExecutionInvariant
import TamarinDyLean.ProtocolProofs.NamedInvariant

namespace WhoDunit.Blame
open Tamarin.Semantics
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

structure Context where
  ex : Exe
  valid : Valid ex
  adm : deep.IsAdmissibleTrace ex.trace
  θ : Valuation FV PV
  typed : θ.RespectsSorts deep.sig

abbrev Selected (ex : Exe) (sid x y : V) := ∃ i σ, Fired ex i R[8] σ ∧ sid = X σ "sid.1" ∧ x = P σ "x.1" ∧ y = P σ "y.1"
abbrev Session (ex : Exe) (sid x y : V) := Selected ex sid x y ∧ x ≠ y
abbrev Choice (ex : Exe) (sid value : V) := ∃ i σ, Fired ex i R[18] σ ∧ sid = X σ "sid.1" ∧ value = X σ "v.1"
abbrev Corrupted (ex : Exe) (p : V) := ∃ t, ex.trace.actionOccursAt ⟨"Corrupted",false,[Q (message p)]⟩ t

private def selectionPath : IndexedBudget.Fields := [("State_111",0),
  ("State_1111",1),
  ("State_11111",2),
  ("State_111111",3)]

private theorem selectionStep {ex : Exe} (valid : Valid ex) {i j σ τ}
    (f : Fired ex i R[8] σ) (g : Fired ex j R[8] τ) (h : X σ "sid.1" = X τ "sid.1") : i = j := by
  let outputs : IndexedBudget.Fields := [("State_1111111",5)]
  apply IndexedBudget.uniqueOutput valid selectionPath outputs (by decide +kernel) clean (Q (msg σ "sid.1"))
      f.within g.within (p := R[8].conclusions[0].inst E σ) (q := R[8].conclusions[0].inst E τ)
  · rw [f.same]; exact .head _
  · rw [g.same]; exact .head _
  · rfl
  · exact congrArg some (equalClass h).symm
private def choicePath : IndexedBudget.Fields := [("State_111",0),
  ("State_1111",1),
  ("State_11111",2),
  ("State_111111",3),
  ("State_1111111",5),
  ("State_11111112",5),
  ("State_111111121",5),
  ("State_1111111211",5),
  ("State_11111112111",5),
  ("State_111111121111",5),
  ("State_1111111211111",5),
  ("State_11111112111111",5)]

private theorem choiceStep {ex : Exe} (valid : Valid ex) {i j σ τ}
    (f : Fired ex i R[18] σ) (g : Fired ex j R[18] τ) (h : X σ "sid.1" = X τ "sid.1") : i = j := by
  let outputs : IndexedBudget.Fields := [("State_111111121111111",5)]
  apply IndexedBudget.uniqueOutput valid choicePath outputs (by decide +kernel) clean (Q (msg σ "sid.1"))
      f.within g.within (p := R[18].conclusions[0].inst E σ) (q := R[18].conclusions[0].inst E τ)
  · rw [f.same]; exact .head _
  · rw [g.same]; exact .head _
  · rfl
  · exact congrArg some (equalClass h).symm

theorem sameStep {ex i j r σ τ} (f : Fired ex i r σ) (g : Fired ex j r τ) (eq : i = j) :
    r.inst E σ = r.inst E τ := by subst j; exact f.same.symm.trans g.same

theorem selectedNames {ex sid x y x' y'} (valid : Valid ex) (a : Selected ex sid x y)
    (b : Selected ex sid x' y') : x = x' ∧ y = y' := by
  obtain ⟨i,σ,f,h,rfl,rfl⟩ := a
  obtain ⟨j,τ,g,h',rfl,rfl⟩ := b
  have eq := sameStep f g (selectionStep valid f g (h.symm.trans h'))
  have extract (n : Nat) := congrArg (fun s : GroundRuleInstance FV PV E =>
    (s.conclusions.head?.map Fact.args).getD [] |>.getD n (Q (.pub "0".toUTF8))) eq
  exact ⟨congrArg view (extract 0),congrArg view (extract 1)⟩

theorem chosenValue {ex sid a b} (valid : Valid ex) (left : Choice ex sid a) (right : Choice ex sid b) : a = b := by
  obtain ⟨i,σ,f,h,rfl⟩ := left
  obtain ⟨j,τ,g,h',rfl⟩ := right
  have eq := sameStep f g (choiceStep valid f g (h.symm.trans h'))
  exact congrArg (fun r : GroundRuleInstance FV PV E => view ((r.conclusions.head?.map Fact.args).getD [] |>.getD 6 (Q (.pub "0".toUTF8)))) eq

private theorem tested (ctx : Context) {i r σ} (f : Fired ctx.ex i r σ) (a b : TheoryTerm) (p : Tamarin.Semantics.Fact TheoryTerm)
    (mem : p ∈ r.actions) (ha : a.declared deep.sig = true) (hb : b.declared deep.sig = true)
    (shape : p.inst E σ = ⟨"Pred_Eq",false,[Q (a.inst σ),Q (b.inst σ)]⟩) :
    v (a.inst σ) = v (b.inst σ) := by
  have seen := (f.firingAt ctx.valid).action p mem
  rw [shape] at seen
  exact model.sound respects (ctx.adm.2 deep.restrictions[1] (List.getElem_mem ..) ctx.θ ctx.typed
    (tick i) (a.inst σ) (deep.built_term (by intro h; contradiction) f.sorted a ha)
    (b.inst σ) (deep.built_term (by intro h; contradiction) f.sorted b hb) seen)

theorem distinct (ctx : Context) {i r σ} (f : Fired ctx.ex i r σ) (a b : TheoryTerm) (p : Tamarin.Semantics.Fact TheoryTerm)
    (mem : p ∈ r.actions) (ha : a.declared deep.sig = true) (hb : b.declared deep.sig = true)
    (shape : p.inst E σ = ⟨"Pred_Not_Eq",false,[Q (a.inst σ),Q (b.inst σ)]⟩) :
    v (a.inst σ) ≠ v (b.inst σ) := by
  have seen := (f.firingAt ctx.valid).action p mem
  rw [shape] at seen
  intro eq
  exact ctx.adm.2 deep.restrictions[2] (List.getElem_mem ..) ctx.θ ctx.typed
    (tick i) (a.inst σ) (deep.built_term (by intro h; contradiction) f.sorted a ha)
    (b.inst σ) (deep.built_term (by intro h; contradiction) f.sorted b hb) seen (Msg.cls_eq_iff.mp (equalClass eq))

abbrev signedBy (sig sid value owner : V) := sig = .signed (.pair sid value) (.privateKey owner)

theorem verifiedSenderReport (ctx : Context) {i σ} (f : Fired ctx.ex i R[47] σ) :
    signedBy (X σ "sig1_s.1") (X σ "sid.1") (X σ "v_s.1") (P σ "x.1") := by
  let p := R[47].actions[0]
  have ok := tested ctx f p.args[0] p.args[1] p (.head _) (by decide +kernel) (by decide +kernel) rfl
  obtain ⟨k,sigEq,keyEq⟩ := verified ok
  have key : V.pubKey (.privateKey (P σ "x.1")) = .pubKey (.privateKey k) := keyEq
  obtain rfl := V.privateKey.inj (V.pubKey.inj key)
  exact sigEq

theorem verifiedAuditedReport (ctx : Context) {i σ} (f : Fired ctx.ex i R[49] σ) :
    signedBy (X σ "sig2_s.1") (X σ "sid.1") (X σ "v_a.1") (P σ "x.1") := by
  let p := R[49].actions[0]
  have ok := tested ctx f p.args[0] p.args[1] p (.head _) (by decide +kernel) (by decide +kernel) rfl
  obtain ⟨k,sigEq,keyEq⟩ := verified ok
  have key : V.pubKey (.privateKey (P σ "x.1")) = .pubKey (.privateKey k) := keyEq
  obtain rfl := V.privateKey.inj (V.pubKey.inj key)
  exact sigEq

end WhoDunit.Blame
