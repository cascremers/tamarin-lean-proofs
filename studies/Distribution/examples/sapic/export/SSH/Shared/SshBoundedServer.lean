import Distribution.examples.sapic.export.SSH.Shared.SshBoundedKeys

namespace SSH.Bounded
open Tamarin.Semantics
open Classical
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

abbrev ruleAt (n : Nat) := R.getD n freshRule
abbrev noFact : Fact TheoryTerm := ⟨"",false,[]⟩
abbrev arg0 (r : Nat) := (ruleAt r).premises.getD 0 noFact
abbrev conc0 (r : Nat) := (ruleAt r).conclusions.getD 0 noFact
abbrev act0 (r : Nat) := (ruleAt r).actions.getD 0 noFact
abbrev field (i : Nat) (f : GFact FV PV E) := f.args[i]?.getD (Q (lit "missing"))
def sigArgs (n : Nat) : List TheoryTerm :=
  ((ConstructorOccurrence.obligations signer signatureCols [ruleAt n]).filterMap (fun (_,s) => match s with
    | .application xs => some xs | _ => none)).getD 0 []

abbrev Prior (ex : Exe) (i : Nat) (a b k : C) := ∃ pkP : M, pkP.Built deep.sig ∧ ∃ j : Nat,
  j < i ∧ ex.trace.actionOccursAt (row "AcceptS" [a,b,k,Q pkP]) (tick j)

theorem pkCong {x y : M} (h : Q x = Q y) : Q (pk x) = Q (pk y) := by
  change Msg.cls E (.app "pk" [x]) = Msg.cls E (.app "pk" [y])
  rw [Msg.cls_app,Msg.cls_app]; simp only [List.map_cons,List.map_nil,h]
theorem shareCong {x y : M} (h : Q x = Q y) : Q (share x) = Q (share y) := by
  change Msg.cls E (.app "exp" [lit "g",x]) = Msg.cls E (.app "exp" [lit "g",y])
  rw [Msg.cls_app,Msg.cls_app]; simp only [List.map_cons,List.map_nil,h]

theorem signedAfter {ex i σ} (valid : Valid ex) (fire : Fire ex i (ruleAt 67) σ) :
    Prior ex i (Q (V σ "A.2")) (Q (share (F σ "b.1"))) (Q (pk (σ sVar))) := by
  obtain ⟨ep,found,τ,j,lt,made,same⟩ := fire.origin valid (arg0 67) (.head _)
  change ep ∈ [(ruleAt 66,conc0 66)] at found
  obtain rfl := List.mem_singleton.mp found
  have a : Q (V τ "A.2") = Q (V σ "A.2") := congrArg (field 4) same
  have b : Q (F τ "b.1") = Q (F σ "b.1") := congrArg (field 0) same
  have k : Q (τ sVar) = Q (σ sVar) := congrArg (field 3) same
  have pubBuilt : (pk (τ pVar)).Built deep.sig := by
    apply deep.built_term (by intro h; contradiction) made.sorted (.app "pk" [.var pVar]) (by decide +kernel)
  refine ⟨pk (τ pVar),pubBuilt,j,lt,?_⟩
  rw [← a,← shareCong b,← pkCong k]
  exact (made.firingAt valid).action (act0 66) (.head _)

theorem differentRoles {ex q} (valid : Valid ex) (srv : Issued ex 4 sVar q) (cli : Issued ex 8 pVar q) : False := by
  obtain ⟨i,σ,f,h⟩ := srv
  obtain ⟨j,τ,g,e⟩ := cli
  have impossible := f.allocationConclusionNames g valid (by decide +kernel) (x := .var sVar) (y := .var pVar)
    (.tail _ (.head _)) (.tail _ (.head _)) (h.trans e.symm)
  exact (by decide : ["State_111"] ≠ ["State_111111"]) impossible

def guard (m k : C) : ConstructorOccurrence.SignatureGuard E := fun x y => decide (x=m ∧ y=k)

theorem hitArgs {m k : C} {a b : TheoryTerm} {σ : GS} (hit : ConstructorOccurrence.value signer
    (ConstructorOccurrence.signingGuard (guard m k)) σ (.application [a,b]) ≠ Exposure.clear) :
    Q (a.inst σ) = m ∧ Q (pk (b.inst σ)) = k := by
  by_cases eq : Q (a.inst σ) = m ∧ MsgE.applySym "pk" [Q (b.inst σ)] = k
  · exact ⟨eq.1,(Msg.cls_app (E := E) "pk" [b.inst σ]).trans eq.2⟩
  · apply False.elim
    apply hit
    funext p
    exact decide_eq_false eq

private theorem legitimate {ex i r σ} (valid : Valid ex) (fire : Fire ex i r σ)
    (p : Fact TheoryTerm) (mem : p ∈ r.premises) (k a b : M) (issued : Issued ex 4 sVar (Q k))
    (bad : ¬ ConstructorOccurrence.Clear
      (ConstructorOccurrence.signingGuard (guard (Q (payload (pk k) a b)) (Q (pk k))))
      (constructorOK _ (.inl rfl) _) signatureCols (p.inst E σ)) :
    Prior ex i (Q a) (Q b) (Q (pk k)) := by
  obtain ⟨ep,found,τ,j,lt,made,hit⟩ := ConstructorOccurrence.earlier signer _ _ signatureCols valid fire p mem bad
  let entry (n : Nat) := (ruleAt n,ConstructorOccurrence.Site.application (sigArgs n))
  change ep ∈ [entry 31,entry 40,entry 44,entry 48,entry 52,entry 56,entry 67,entry 153] at found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    have fields := hitArgs (σ := τ) (m := Q (payload (pk k) a b)) (k := Q (pk k)) hit
  all_goals try
    have same : Q (τ pVar) = Q k := pkInjective fields.2
    exact (differentRoles valid issued (same ▸ issuedKey valid made pVar 8 (.inr ⟨rfl,rfl⟩) _ (.head _) (Q (τ pVar)) rfl)).elim
  · have eq : Q (payload (pk (τ sVar)) (V τ "A.2") (share (F τ "b.1"))) = Q (payload (pk k) a b) := fields.1
    obtain ⟨kk,aa,bb⟩ := serverFields eq
    obtain ⟨peer,built,u,earlier,seen⟩ := signedAfter valid made
    rw [kk,aa,bb] at seen
    exact ⟨peer,built,u,by omega,seen⟩
  · have same : Q (V τ "x2") = Q k := pkInjective fields.2
    apply False.elim
    apply serverHidden valid issued made ((ruleAt 153).premises.getD 1 noFact) (.tail _ (.head _))
    change (⟨"K",true,[Q (V τ "x2")]⟩ : GFact FV PV E) = _
    rw [same]

abbrev checkNo (remote : Bool) := if remote then 102 else 22
abbrev acceptNo (remote : Bool) := if remote then 104 else 24
abbrev ephemeral (remote : Bool) := if remote then "aR.1" else "a.1"
abbrev peer (remote : Bool) := if remote then "B.3" else "B.1"
abbrev signature (remote : Bool) : Var := ⟨if remote then "sig.3" else "sig.1",.msg⟩

private theorem authenticated {ex i σ} (remote : Bool) (valid : Valid ex)
    (fire : Fire ex i (ruleAt (checkNo remote)) σ) (adm : deep.IsAdmissibleTrace ex.trace)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig) :
    Prior ex i (Q (share (F σ (ephemeral remote)))) (Q (V σ (peer remote))) (Q (pk (σ sVar))) := by
  let k := σ sVar
  let a := share (F σ (ephemeral remote))
  let b := V σ (peer remote)
  let m := payload (pk k) a b
  let g := guard (Q m) (Q (pk k))
  let p := arg0 (checkNo remote)
  let event := act0 (checkNo remote)
  let term (j : Nat) := event.args.getD j (.pub "")
  have mem : p ∈ (ruleAt (checkNo remote)).premises := by cases remote <;> exact .head _
  have made : Issued ex 4 sVar (Q k) := issuedKey valid fire sVar 4 (.inl ⟨rfl,rfl⟩) p mem (Q k) (by cases remote <;> rfl)
  have built (j : Nat) (hj : j < 2) : ((term j).inst σ).Built deep.sig := by
    apply deep.built_term (by intro h; contradiction) fire.sorted
    match j,hj with | 0,_ | 1,_ => cases remote <;> decide +kernel
  have seen := (fire.firingAt valid).action event (by cases remote <;> exact .head _)
  have good : Q (.app "verify" [σ (signature remote),m,pk k]) = Q (.app "true" []) := by
    have eq := adm.2 deep.restrictions[0] (.head _) θ sorts (tick i) _ (built 0 (by decide)) _ (built 1 (by decide))
    apply Msg.cls_eq_iff.mpr
    cases remote <;> exact eq seen
  have marked := ConstructorOccurrence.markedOfVerificationWithTests tests signer g (verifyOK g) good
    (by change decide (_ = _ ∧ _ = _) = true; exact decide_eq_true ⟨rfl,rfl⟩)
  apply legitimate valid fire p mem k a b made
  exact ConstructorOccurrence.dirtyMarkedVariable (constructorOK _ (.inl rfl) _) signatureCols
    (t := .var (signature remote)) (by cases remote <;> decide +kernel) (by cases remote <;> decide +kernel) marked

theorem accepted {ex i σ} (remote : Bool) (valid : Valid ex)
    (fire : Fire ex i (ruleAt (acceptNo remote)) σ) (adm : deep.IsAdmissibleTrace ex.trace)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig) :
    Prior ex i (Q (share (F σ (ephemeral remote)))) (Q (V σ (peer remote))) (Q (pk (σ sVar))) := by
  obtain ⟨ep,found,τ,j,earlier,made,same⟩ := fire.origin valid (arg0 (acceptNo remote)) (by cases remote <;> exact .head _)
  have only : deep.producers (arg0 (acceptNo remote)).name = [(ruleAt (checkNo remote),conc0 (checkNo remote))] := by
    cases remote <;> rfl
  rw [only] at found
  obtain rfl := List.mem_singleton.mp found
  obtain ⟨pkP,built,u,lt,ev⟩ := authenticated remote valid made adm θ sorts
  have a : Q (F τ (ephemeral remote)) = Q (F σ (ephemeral remote)) := by cases remote <;> exact congrArg (field 0) same
  have b : Q (V τ (peer remote)) = Q (V σ (peer remote)) := by cases remote <;> first | exact congrArg (field 4) same | exact congrArg (field 8) same
  have k : Q (τ sVar) = Q (σ sVar) := by cases remote <;> first | exact congrArg (field 3) same | exact congrArg (field 4) same
  rw [shareCong a,b,pkCong k] at ev
  exact ⟨pkP,built,u,by omega,ev⟩

end
end SSH.Bounded
