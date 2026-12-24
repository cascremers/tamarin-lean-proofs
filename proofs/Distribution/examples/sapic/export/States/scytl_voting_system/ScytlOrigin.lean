import Distribution.examples.sapic.export.States.scytl_voting_system.ScytlCodes

namespace Scytl_Voting_System.Safety.Check
open Tamarin.Semantics
set_option maxHeartbeats 14000000
set_option maxRecDepth 10000

variable {ctx : Context} {i : Nat} {σ : GS} {r : Rule} {g j id x : M}

theorem atomSafe (h : Atom x) : Safe ctx x := by
  obtain ⟨_,rfl⟩ := h
  exact True.intro

theorem privateKey (a : M) : Safe ctx (key (honest a)) := by
  refine ⟨True.intro,?_⟩
  rintro ⟨⟨n,h⟩,_⟩
  contradiction

theorem clean : deep.protocolAndDeductionRules.all (fun r =>
    r.conclusions.all (·.name != "Fr")) = true := by decide +kernel

-- Even a disclosed voter key cannot coincide with the global code key.
theorem distinctKey (e : Voter ctx id) : Safe ctx (key id) := by
  refine ⟨atomSafe e.1,?_⟩
  rintro ⟨_,k,τ,other,eq⟩
  obtain ⟨_,j,σ,f,rfl⟩ := e
  have same : Q (val σ "eid.1") = Q (val τ "globalCGKP.1") :=
    (classNorm _).symm.trans ((congrArg Q eq).trans (classNorm _))
  have ij := ctx.ex.fresh_consumers_unique ctx.valid (fun rr hr p hp => bne_iff_ne.mp
    (List.all_eq_true.mp (List.all_eq_true.mp clean rr hr) p hp)) (Q (val σ "eid.1"))
    f.within other.within (f.same ▸ .tail _ (.head _))
    (by rw [same,other.same]; exact .tail _ (.head _))
  subst k
  have impossible : ("State_111111111111111112111" : String) = "State_11111" :=
    congrArg (fun r : GroundRuleInstance FV PV E => r.conclusions.head?.map Fact.name |>.getD "")
      (f.same.symm.trans other.same)
  exact absurd impossible (by decide +kernel)

theorem outsider (e : Voter ctx id) (g x : M) :
    Safe ctx (code (key g) (weight (key id) x)) := by
  intro u v a _ _
  have bad {z : M} (h : weight (key id) x = weight (key (honest a)) z) : False := by
    have same : id = honest a := (List.cons.inj (Term.app.inj (List.cons.inj (Term.app.inj h).2).1).2).1
    obtain ⟨n,rfl⟩ := e.1
    contradiction
  exact ⟨fun _ h => (bad h).elim,fun h => (bad h).elim⟩

theorem assigned (f : IsFire ctx.ex i r σ) (s : String) : Built (val σ s) :=
  f.sorted ⟨s,.msg⟩

theorem atX (f : IsFire ctx.ex i r σ) (s : String) : Built (X σ s) :=
  normBuilt (assigned f s)

theorem equal (ctx : Context) {x y : M} (hx : Built x) (hy : Built y)
    (seen : ctx.ex.trace.actionOccursAt ⟨"Pred_Eq",false,[Q x,Q y]⟩ (time i)) :
    norm x = norm y :=
  normal.sound respects (ctx.adm.2 deep.restrictions[2] (List.getElem_mem ..) ctx.θ ctx.ht
    (time i) x hx y hy seen)

theorem binary {a b : M} (f : FunctionSymbolName) (h : deep.sig.hasSym f 2 = true)
    (ha : Built a) (hb : Built b) : Built (.app f [a,b]) :=
  .app _ _ h (by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · obtain rfl := List.mem_singleton.mp hx
      exact hb)

theorem keyB (h : Built x) : Built (key x) := unary "sk" rfl h
theorem pkB (h : Built x) : Built (pkey x) := unary "pub" rfl h
theorem honestB (h : Built x) : Built (honest x) := unary "honest" rfl h
theorem voteB (h : Built x) : Built (vote x) := unary "v" rfl h
theorem authB (h : Built x) : Built (auth x) := unary "cc" rfl h
theorem codeB {x y} (a : Built x) (b : Built y) : Built (code x y) := binary "f" rfl a b
theorem weightB {x y} (a : Built x) (b : Built y) : Built (weight x y) := binary "w" rfl a b
theorem signB {x y} (a : Built x) (b : Built y) : Built (signed x y) := binary "sign_u" rfl a b
theorem pairB {x y} (a : Built x) (b : Built y) : Built (pair x y) := binary "pair" rfl a b
theorem rcB (a : Built g) (b : Built id) (c : Built j) : Built (rc g id j) :=
  codeB (keyB a) (weightB (keyB b) (voteB c))
theorem fcB (a : Built g) (b : Built id) : Built (fc g id) :=
  codeB (keyB a) (weightB (keyB b) (authB b))

theorem returnChecked (f : IsFire ctx.ex i R[29] σ) :
    X σ "RC_Set.1" = rc (X σ "globalCGKP.1") (honest (X σ "id_seed.1")) (X σ "X_J.1") :=
  equal (i := i) ctx (assigned f "RC_Set.1")
    (rcB (assigned f "globalCGKP.1") (honestB (assigned f "id_seed.1")) (assigned f "X_J.1"))
    ((f.firingAt ctx.valid).action _ (.head _))

theorem finalChecked (f : IsFire ctx.ex i R[36] σ) :
    X σ "offeredFC.1" = fc (X σ "globalCGKP.1") (honest (X σ "id_seed.1")) :=
  equal (i := i) ctx (assigned f "offeredFC.1")
    (fcB (assigned f "globalCGKP.1") (honestB (assigned f "id_seed.1")))
    ((f.firingAt ctx.valid).action _ (.head _))

theorem pkChecked (f : IsFire ctx.ex i R[55] σ) :
    X σ "PkId.1" = pkey (key (X σ "ClientId.1")) :=
  equal (i := i) ctx (assigned f "PkId.1") (unary "pk" rfl (assigned f "ClientId.1"))
    ((f.firingAt ctx.valid).action _ (.head _))

abbrev Checked (p id c ec w z : M) := reduce "verifP" [p,pkey (key id),c,ec,w,z] = yes

theorem proofChecked (f : IsFire ctx.ex i R[57] σ) :
    Checked (pkey (key (X σ "election.1"))) (X σ "ClientId.1") (X σ "C.1")
      (X σ "EC.1") (X σ "W.1") (X σ "P.1") := by
  let tests : List M := [pkey (key (val σ "election.1")),.app "pk" [val σ "ClientId.1"],
    val σ "C.1",val σ "EC.1",val σ "W.1",val σ "P.1"]
  have h : Built (.app "verifP" tests) := by
    refine .app _ _ rfl ?_
    intro x hx
    simp only [tests,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pkB (keyB (assigned f _))
    · exact unary "pk" rfl (assigned f _)
    all_goals exact assigned f _
  exact equal (i := i) ctx h yesBuilt ((f.firingAt ctx.valid).action _ (.head _))

theorem weightChecked (f : IsFire ctx.ex i R[68] σ) :
    X σ "W.1" = weight (key (X σ "ClientId.1")) (vote (X σ "j.1")) := by
  have eq : Term.app "h" [code (key (X σ "globalCGKP.1")) (X σ "W.1")] =
      Term.app "h" [rc (X σ "globalCGKP.1") (X σ "ClientId.1") (X σ "j.1")] :=
    equal (i := i) ctx (unary "h" rfl (codeB (keyB (assigned f "globalCGKP.1")) (assigned f "W.1")))
      (unary "h" rfl (rcB (assigned f "globalCGKP.1") (assigned f "ClientId.1") (assigned f "j.1")))
      ((f.firingAt ctx.valid).action _ (.head _))
  exact (List.cons.inj (List.cons.inj (Term.app.inj (List.cons.inj (Term.app.inj eq).2).1).2).2).1

theorem signatureChecked (f : IsFire ctx.ex i R[72] σ) :
    X σ "CM.1" = weight (key (X σ "ClientId.1")) (auth (X σ "ClientId.1")) := by
  let k := key (val σ "signature.1")
  let g := val σ "globalCGKP.1"
  let id := val σ "ClientId.1"
  have h : Built (.app "verifS" [pkey k,code (key g) (val σ "CM.1"),signed k (fc g id)]) := by
    refine .app _ _ rfl ?_
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact pkB (keyB (assigned f _))
    · exact codeB (keyB (assigned f _)) (assigned f _)
    · exact signB (keyB (assigned f _)) (fcB (assigned f _) (assigned f _))
  have ok := equal (i := i) ctx h yesBuilt ((f.firingAt ctx.valid).action _ (.head _))
  change @ite M _ _ yes _ = yes at ok
  split at ok
  · rename_i h
    exact (List.cons.inj (List.cons.inj (Term.app.inj h.2).2).2).1
  · exact absurd (Term.app.inj ok).1 (by decide +kernel)

theorem reify (q : C) : Q (view q) = q := by
  induction q using Quotient.inductionOn with
  | _ x => exact classNorm x

theorem event (name : String) (xs : List C)
    (seen : ctx.ex.trace.actionOccursAt ⟨name,false,xs⟩ (time i)) :
    Event ctx name (xs.map view) := by
  refine ⟨time i,?_⟩
  have eq : (xs.map view).map Q = xs := by
    clear seen
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.map_cons,List.map_cons,reify,ih]
  rw [eq]
  exact seen

theorem confirmation (f : IsFire ctx.ex i R[31] σ) :
    Confirmed ctx (honest (X σ "id_seed.1")) (X σ "globalCGKP.1") (X σ "X_J.1") :=
  event (ctx := ctx) (i := i) "Confirmed" (R[31].actions[0].inst E σ).args
    ((f.firingAt ctx.valid).action _ (.head _))

theorem record (f : IsFire ctx.ex i R[74] σ)
    (cm : X σ "CM.1" = weight (key (X σ "ClientId.1")) (auth (X σ "ClientId.1")))
    (ballot : ValidBallot (pkey (key (X σ "election.1"))) (X σ "ClientId.1") (X σ "j.1")
      (X σ "C.1") (X σ "W.1") (X σ "EC.1") (X σ "PkId.1") (X σ "P.1")) :
    Recorded ctx (X σ "ClientId.1") (X σ "globalCGKP.1") (X σ "j.1") := by
  refine ⟨_,key (X σ "signature.1"),_,_,_,_,_,pkB (keyB (atX f "election.1")),keyB (atX f _),
    atX f "C.1",atX f "W.1",atX f "EC.1",atX f "PkId.1",atX f "P.1",fcB (atX f _) (atX f _),ballot,?_⟩
  have seen := event (ctx := ctx) (i := i) "HasVoted" (R[74].actions[0].inst E σ).args
    ((f.firingAt ctx.valid).action _ (.head _))
  change Event ctx "HasVoted" [_,_,_,_,_,code (key (X σ "globalCGKP.1")) (X σ "CM.1"),_] at seen
  rw [cm] at seen
  exact seen

theorem disclosed (a : Voter ctx id) : Safe ctx (auth id) := by
  intro _ _ _ b eq
  obtain ⟨_,rfl⟩ := a.1
  contradiction

end Scytl_Voting_System.Safety.Check
