import Distribution.examples.asiaccs20_eccDAA.QUOTE.TPM_DAA_JoinQuotePCR_with_fix_BSN.DaaQuoteBsnUnforgeableProofs
import Shared.Commands.DaaQuoteProofCommands

namespace TPM_DAA_JoinQuote_with_fix_BSN.QuoteFrame
open Tamarin.Semantics JoinAlgebra
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

/-- Registration and channel provenance hold independently of compromise. -/
structure History where
  ex : Exe
  valid : Valid ex
  adm : deep.IsAdmissibleTrace ex.trace
  θ : Valuation FV PV
  ht : θ.RespectsSorts deep.sig

variable {ctx : History} {i j : Nat} {r : Rule} {σ τ : GS} {x y z p h k t : M}

run_cmd DaaQuoteProofCommands.reuse .identity "theorem event" "end TPM" [("Context", "History"), ("restrictions[4]", "restrictions[5]"), ("restrictions[3]", "restrictions[4]"), ("restrictions[2]", "restrictions[3]")]

run_cmd DaaQuoteProofCommands.reuse .knowledge "theorem started" "theorem unrevealed" [("Context", "History")]

open QuoteSecurity (tag tailAt item response point)

def Registered (H : History) (p h k f : M) : Prop :=
  ∃ i σ, Fire H.ex i R[11] σ ∧ p = P σ "PS" ∧ h = P σ "AS" ∧
    k = ek (F σ "TPM_EK_Seed") ∧ f = F σ "f"

def Request (H : History) (p h k t : M) : Prop :=
  ∃ i σ, Fire H.ex i R[35] σ ∧ p = P σ "PS" ∧ h = P σ "AS" ∧
    k = ek (F σ "TPM_EK_Seed") ∧ t = tag (F σ "pcr_set")

theorem requestKey (a : Request ctx p h k t) (b : Request ctx p h k' t) : k = k' := by
  obtain ⟨i,σ,f,_,_,rfl,rfl⟩ := a
  obtain ⟨j,τ,g,_,_,rfl,same⟩ := b
  have eq := (List.cons.inj (Term.app.inj same).2).1
  have cls : Q (Fr σ "pcr_set") = Q (Fr τ "pcr_set") :=
    (classNorm _).symm.trans ((congrArg Q eq).trans (classNorm _))
  have ij := ctx.ex.fresh_consumers_unique ctx.valid (fun rr hr p hp => bne_iff_ne.mp
    (List.all_eq_true.mp (List.all_eq_true.mp clean rr hr) p hp)) (Q (Fr σ "pcr_set")) f.within g.within
    (by rw [f.same]; exact .tail _ (.head _)) (by rw [cls,g.same]; exact .tail _ (.head _))
  subst j
  exact congrArg (fun s : GroundRuleInstance FV PV E =>
    view ((s.conclusions[1]?.map Fact.args).getD [] |>.getD 2 (Q (lit "missing")))) (f.same.symm.trans g.same)

abbrev Channel (H : History) (a b m : M) :=
  (tailAt 4 m = lit "TPM2_Quote" → Request H b a (item 0 m) (item 3 m)) ∧
  (tailAt 3 m = lit "ret_TPM2_Quote" → ∀ r chall key, item 1 m = response r chall key →
    ∃ k, Request H a b k (atArg 0 (item 0 m)) ∧ Registered H a b k key)

abbrev Verified (H : History) (s : M) :=
  ∃ i σ, Fire H.ex i R[38] σ ∧ s = view ((R[38].actions[6].inst E σ).args.getD 1 (Q (lit "missing")))

def state (H : History) (name : String) (xs : List M) : Prop :=
  let v := fun i => xs.getD i (lit "missing")
  match name with
  | "Issuer_Initialised" => Started H "Issuer_Init" (v 0)
  | "TPM_Initialised" => Started H "TPM_Init" (v 0)
  | "Host_Initialised" => Started H "Host_Init" (v 0)
  | "F_Paired" => Linked H (v 0) (v 1)
  | "TPM_DAA_SK" => ∃ h, Registered H (v 0) h (v 1) (v 2) ∧ Linked H (v 0) h
  | "Out_S" => Channel H (v 0) (v 1) (v 2)
  | "Sec" | "In_S" => Channel H (v 0) (v 1) (v 2) ∧ Linked H (v 0) (v 1)
  | "Host_State_09" => Request H (v 0) (v 1) (v 2) (v 5)
  | "SignatureVerified" => Verified H (v 1)
  | _ => True

abbrev HoldsAt (H : History) (p : GFact FV PV E) := state H p.name (p.args.map view)
abbrev Preserves (H : History) (r : Rule) :=
  ∀ {i σ}, Fire H.ex i r σ → (∀ p ∈ r.premises, HoldsAt H (p.inst E σ)) →
    ∀ q ∈ r.conclusions ++ r.actions, HoldsAt H (q.inst E σ)

local macro "unrelatedMessage" : tactic => `(tactic|
  constructor <;> intro eq <;> first
    | exact (of_decide_eq_false (by decide +kernel)) eq
    | (cases eq <;> done))

/-- A fixed channel terminator distinguishes the request and response from every
other message shape used by a protocol rule. -/
theorem platform (ctx : History) {r : Rule}
    (hr : r ∈ [R[0], R[1], R[2], R[3], R[4], R[5], R[6], R[7], R[8], R[9], R[10], R[11], R[12], R[13]]) : Preserves ctx r := by
  intro i σ f pre q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals repeat' first
    | exact (List.not_mem_nil h).elim
    | obtain rfl | h := List.mem_cons.mp h
    | exact True.intro
  all_goals try (exact ⟨(pre _ (.head _)),(pre _ (.tail _ (.head _)))⟩)
  all_goals try (have a := pre _ (.head _); exact ⟨a.1,a.2⟩)
  all_goals try (exact ⟨Msg.Built.pub _,rfl,tick i,(f.firingAt ctx.valid).action _ (.head _)⟩)
  all_goals try (exact started (ctx := ctx) f "PS" "TPM_Init" ((f.firingAt ctx.valid).action _ (.head _)))
  all_goals try (exact started (ctx := ctx) f "AS" "Host_Init" ((f.firingAt ctx.valid).action _ (.head _)))
  all_goals try unrelatedMessage
  · exact .inr (bound (ctx := ctx) f (pre _ (.head _)) (pre _ (.tail _ (.head _))) (pre _ (.tail _ (.tail _ (.head _)))))
  · exact .inl (bound (ctx := ctx) f (pre _ (.head _)) (pre _ (.tail _ (.head _))) (pre _ (.tail _ (.tail _ (.head _)))))
  · exact ⟨_,⟨i,σ,f,rfl,rfl,rfl,rfl⟩,Or.symm (pre _ (.head _)).2⟩

theorem enrolment (ctx : History) {r : Rule}
    (hr : r ∈ [R[14], R[15], R[16], R[17], R[18], R[19], R[20], R[21], R[22], R[23], R[24], R[25], R[26], R[27], R[28]]) : Preserves ctx r := by
  intro i σ f pre q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals repeat' first
    | exact (List.not_mem_nil h).elim
    | obtain rfl | h := List.mem_cons.mp h
    | exact True.intro
  all_goals try unrelatedMessage

theorem prepare (ctx : History) {r : Rule}
    (hr : r ∈ [R[29], R[30], R[31], R[32], R[33], R[34], R[35], R[36], R[37], R[38]]) : Preserves ctx r := by
  intro i σ f pre q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals repeat' first
    | exact (List.not_mem_nil h).elim
    | obtain rfl | h := List.mem_cons.mp h
    | exact True.intro
  all_goals try unrelatedMessage
  · exact ⟨fun _ => ⟨i,σ,f,rfl,rfl,rfl,rfl⟩,fun eq => by cases eq⟩
  · exact ⟨i,σ,f,rfl,rfl,rfl,rfl⟩
  · have a := pre _ (.head _)
    obtain ⟨host,reg,link⟩ := pre _ (.tail _ (.head _))
    refine ⟨fun eq => absurd (show lit "ret_TPM2_Quote" = lit "TPM2_Quote" from eq) (by decide +kernel),?_⟩
    intro _ r v key eq
    have same := congrArg (fun z => atArg 1 (atArg 1 z)) eq
    change F σ "f" = key at same
    have hostEq : P σ "AS" = host := partner (Or.symm a.2) link
    refine ⟨ek (F σ "TPM_EK_Seed"),a.1.1 rfl,?_⟩
    change Registered ctx (P σ "PS") (P σ "AS") (ek (F σ "TPM_EK_Seed")) key
    rw [hostEq,←same]
    exact reg
  · exact ⟨i,σ,f,rfl⟩

private def tracked (name : String) : Bool :=
  ["Issuer_Initialised","TPM_Initialised","Host_Initialised","F_Paired","TPM_DAA_SK",
   "Out_S","Sec","In_S","Host_State_09","SignatureVerified"].contains name

private theorem skipped (ctx : History) {p : GFact FV PV E} (hp : tracked p.name = false) : HoldsAt ctx p := by
  unfold HoldsAt state
  split <;> first | trivial | (rename_i eq; simp [tracked,eq] at hp)

theorem preserves (ctx : History) {r : Rule} (hr : r ∈ R ++ [freshRule]) : Preserves ctx r := by
  let setup := R.take 14
  let enrol := (R.drop 14).take 15
  let prep := (R.drop 29).take 10
  have parts : R ++ [freshRule] = ((setup ++ enrol) ++ prep) ++ (R.drop 39 ++ [freshRule]) := by rfl
  rw [parts] at hr
  simp only [List.mem_append] at hr
  rcases hr with ((h | h) | h) | (h | h)
  · intro i σ f; exact platform ctx h f
  · intro i σ f; exact enrolment ctx h f
  · intro i σ f; exact prepare ctx h f
  all_goals
    intro i σ f pre q mem
    apply skipped
    change tracked q.name = false
  · have rest : (R.drop 39).all (fun t => (t.conclusions ++ t.actions).all fun c => !tracked c.name) = true := by decide +kernel
    simpa using List.all_eq_true.mp (List.all_eq_true.mp rest r h) q mem
  · obtain rfl := List.mem_singleton.mp h
    change q ∈ [_] at mem
    obtain rfl := List.mem_singleton.mp mem
    rfl

theorem premise (H : History) {i σ r} (f : Fire H.ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises) :
    HoldsAt H (p.inst E σ) :=
  Execution.Fired.premise_invariant (T := deep) H.valid (HoldsAt H)
    (fun fire hr => preserves H hr fire) f _ mem

theorem quotedKey (H : History) {i σ} (f : Fire H.ex i R[37] σ) :
    Registered H (P σ "PS") (P σ "AS") (ek (F σ "TPM_EK_Seed")) (X σ "f") := by
  have channel := premise H f R[37].premises[0] (.head _)
  have req := premise H f R[37].premises[1] (.tail _ (.head _))
  obtain ⟨k,sent,registered⟩ := channel.1.2 rfl (X σ "r_cv1") (X σ "h2") (X σ "f") rfl
  have same := requestKey (ctx := H) req sent
  change ek (F σ "TPM_EK_Seed") = k at same
  rw [same]
  exact registered

end TPM_DAA_JoinQuote_with_fix_BSN.QuoteFrame
