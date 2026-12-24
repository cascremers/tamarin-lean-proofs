import Distribution.examples.idbased.BP_IBS_4.IdBasedIBS4Pairing

namespace BP_IBS_4.Signature
open Tamarin.Semantics
noncomputable section

def Master (ex : Exe) (m : C) := ∃ i σ, Fire ex i R[3] σ ∧ cls (F σ "IBMasterPrivateKey") = m
def Auth (ex : Exe) (pk : C) := ∃ m, Master ex m ∧ pk = pmQ m base

def session (ex : Exe) (f : GFact FV PV E) : Prop :=
  match f.name,f.args with
  | "IB_MasterPrivateKey",[k,x] => k = cls (lit "AUTH") → Master ex x
  | "IB_Identity",[_,_,pk,_,_,_] => Auth ex pk
  | "St_Ini_1",[_,_,pk,_,_,_,x,a] => Auth ex pk ∧ x = pmQ a base
  | "St_Resp_1",[_,_,pk,_,_,_,y,_,x,k] =>
    Auth ex pk ∧ ∃ b, y = pmQ b base ∧ k = derived b pk x
  | _,_ => True

theorem sessionStep {ex : Exe} {r : Rule} {i σ} (f : Fire ex i r σ) (mem : r ∈ R ++ [freshRule])
    (pre : ∀ p ∈ r.premises, session ex (p.inst E σ)) (p) (hm : p ∈ r.conclusions ++ r.actions) :
    session ex (p.inst E σ) := by
  change r ∈ [R[0], R[1], R[2], R[3], R[4], R[5], R[6], R[7], R[8], R[9], R[10], R[11], R[12], R[13], R[14], R[15], R[16], R[17], R[18], R[19], R[20], R[21], R[22], R[23], R[24], R[25], R[26], R[27], R[28], R[29], R[30],freshRule] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
  · intro _
    exact ⟨i,σ,f,rfl⟩
  · intro eq
    exact (separation (target ex (cls (lit "")) (cls (lit ""))) eq.symm).elim
  · have mp := pre R[5].premises[0] (.head _)
    change cls (lit "AUTH") = cls (lit "AUTH") → Master ex (cls (V σ "Auth_IBMasterPrivateKey")) at mp
    exact ⟨_,mp rfl,(binaryClass _ _ _).symm⟩
  · have kp := pre R[6].premises[1] (.tail _ (.head _))
    change Auth ex (cls (V σ "Auth_pk")) at kp
    exact ⟨kp,(binaryClass _ _ _).symm⟩
  · have kp := pre R[7].premises[0] (.head _)
    change Auth ex (cls (V σ "Auth_pk")) at kp
    exact ⟨kp,cls (F σ "b"),(binaryClass _ _ _).symm,keyClass _ _ _⟩

theorem uniqueMaster {ex : Exe} (valid : Valid ex) (adm : deep.IsAdmissibleTrace ex.trace)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig) {m n} (left : Master ex m) (right : Master ex n) : m = n := by
  obtain ⟨i,σ,f,rfl⟩ := left
  obtain ⟨j,τ,g,rfl⟩ := right
  have a := (f.firingAt valid).action R[3].actions[0] (.head _)
  have b := (g.firingAt valid).action R[3].actions[0] (.head _)
  have once : timeOf i = timeOf j := adm.2 deep.restrictions[2] (List.getElem_mem ..) θ sorts
    (lit "AUTH") (.pub _) (timeOf i) (timeOf j) ⟨a,b⟩
  have ij : i = j := by unfold timeOf at once; exact Nat.add_right_cancel (show i + 1 = j + 1 by exact_mod_cast once)
  subst j
  have same := f.same.symm.trans g.same
  exact (List.cons.inj (congrArg Fact.args (List.cons.inj (congrArg GroundRuleInstance.premises same)).1)).1

theorem sameAuth {ex : Exe} (valid : Valid ex) (adm : deep.IsAdmissibleTrace ex.trace)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig) {x y} (left : Auth ex x) (right : Auth ex y) :
    ∃ m, x = pmQ m base ∧ y = pmQ m base := by
  obtain ⟨m,hm,rfl⟩ := left
  obtain ⟨n,hn,rfl⟩ := right
  obtain rfl := uniqueMaster valid adm θ sorts hm hn
  exact ⟨_,rfl,rfl⟩

end
end BP_IBS_4.Signature
