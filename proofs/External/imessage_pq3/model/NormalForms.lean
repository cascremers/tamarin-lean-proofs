import External.imessage_pq3.model.RatchetKeys
import TamarinDyLean.ProtocolProofs.WeightedNormalForm
import TamarinDyLean.ProtocolProofs.NormalConstructor

namespace iMessagePQ3.NormalForms
open Tamarin.Semantics TamarinDyLean SessionIndex RatchetKeys
private abbrev T := sourceTheory
private abbrev A := T.sig.acEquations
private abbrev W := T.sig.rewriteRules
private abbrev M := Msg FV PV
abbrev Normal (x : M) := NormalForm T.sig x

private def cost (f : Tamarin.Semantics.FunctionSymbolName) : Nat := if f == "exp" then 2 else 1

private theorem builtApp {f xs} (decl : T.sig.hasSym f xs.length = true) :
    Msg.Built T.sig (.app f xs : M) ↔ ∀ x ∈ xs, Msg.Built T.sig x :=
  ⟨fun h x hx => Msg.Built.sub (.arg hx (.refl _)) h,fun h => .app _ _ decl h⟩

private theorem builtPlus (x y : M) :
    Msg.Built T.sig (.app "%+" [x,y] : M) ↔ x.IsNat ∧ y.IsNat := by
  constructor
  · intro h
    cases h with
    | nat _ _ hn => exact isNat_plus_iff.mp hn
    | app _ _ decl _ => exact False.elim ((by decide : T.sig.hasSym "%+" 2 ≠ true) decl)
  · intro h
    exact .nat _ rfl (.plus h.1 h.2)

private theorem ordinary (f : Tamarin.Semantics.FunctionSymbolName) (a : (f != "%1") = true) (b : (f != "%+") = true) (xs : List M) : ¬ Msg.IsNat (.app f xs : M) :=
  not_isNat_of_ne (f := f.text) (bne_iff_ne.mp a) (bne_iff_ne.mp b) xs

private abbrev EqualWeight (x y : M) := WeightedNormalForm.weight cost x = WeightedNormalForm.weight cost y ∧
  WeightedNormalForm.Well T.sig x y ∧ WeightedNormalForm.Well T.sig y x
private abbrev Decreases (x y : M) := WeightedNormalForm.weight cost y < WeightedNormalForm.weight cost x ∧
  WeightedNormalForm.Well T.sig x y

private theorem laws : WeightedNormalForm.Laws T.sig cost := by
  constructor
  · intro e he θ
    change e ∈ [A[0],A[1],A[2],A[3]] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    all_goals first
      | change EqualWeight (.app "mult" [(θ 0),(.app "mult" [(θ 1),(θ 2)])]) (.app "mult" [(.app "mult" [(θ 0),(θ 1)]),(θ 2)])
      | change EqualWeight (.app "mult" [(θ 0),(θ 1)]) (.app "mult" [(θ 1),(θ 0)])
      | change EqualWeight (.app "%+" [(θ 0),(.app "%+" [(θ 1),(θ 2)])]) (.app "%+" [(.app "%+" [(θ 0),(θ 1)]),(θ 2)])
      | change EqualWeight (.app "%+" [(θ 0),(θ 1)]) (.app "%+" [(θ 1),(θ 0)])
    all_goals
      constructor
      · simp +decide only [WeightedNormalForm.weight,cost,if_false,if_true,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] <;> omega
      · simp (disch := first | decide +kernel | (simp only [List.length_cons,List.length_nil]; decide +kernel)) only
          [WeightedNormalForm.Well,builtPlus,isNat_plus_iff,builtApp,ordinary,List.forall_mem_cons,List.forall_mem_nil,and_true] <;> grind
  · intro e he θ
    change e ∈ [W[0],W[1],W[2],W[3],W[4],W[5],W[6],W[7],W[8],W[9],W[10],W[11],W[12],W[13],W[14],W[15],W[16],W[17],W[18],W[19],W[20],W[21]] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | change Decreases (.app "fst" [(.app "pair" [(θ 0),(θ 1)])]) (θ 0)
      | change Decreases (.app "snd" [(.app "pair" [(θ 0),(θ 1)])]) (θ 1)
      | change Decreases (.app "verify" [(.app "sign" [(θ 0),(θ 1)]),(θ 0),(.app "pk" [(θ 1)])]) (.app "true" [])
      | change Decreases (.app "sdec" [(.app "senc" [(θ 0),(θ 1)]),(θ 1)]) (θ 0)
      | change Decreases (.app "concat" [(.app "prefix" [(θ 0)]),(.app "suffix" [(θ 0)])]) (θ 0)
      | change Decreases (.app "decap" [(.app "encap" [(θ 0),(.app "pqpk" [(θ 1)])]),(θ 1)]) (θ 0)
      | change Decreases (.app "default" [(.app "Just" [(θ 0)]),(θ 1)]) (θ 0)
      | change Decreases (.app "default" [(.app "None" []),(θ 0)]) (θ 0)
      | change Decreases (.app "unjust" [(.app "Just" [(θ 0)])]) (θ 0)
      | change Decreases (.app "exp" [(.app "exp" [(θ 0),(θ 1)]),(θ 2)]) (.app "exp" [(θ 0),(.app "mult" [(θ 1),(θ 2)])])
      | change Decreases (.app "exp" [(θ 0),(.app "one" [])]) (θ 0)
      | change Decreases (.app "mult" [(θ 0),(.app "one" [])]) (θ 0)
      | change Decreases (.app "mult" [(θ 0),(.app "inv" [(θ 0)])]) (.app "one" [])
      | change Decreases (.app "exp" [(.app "DH_neutral" []),(θ 0)]) (.app "DH_neutral" [])
      | change Decreases (.app "inv" [(.app "inv" [(θ 0)])]) (θ 0)
      | change Decreases (.app "inv" [(.app "one" [])]) (.app "one" [])
      | change Decreases (.app "mult" [(.app "inv" [(θ 0)]),(.app "inv" [(θ 1)])]) (.app "inv" [(.app "mult" [(θ 0),(θ 1)])])
      | change Decreases (.app "mult" [(.app "inv" [(.app "mult" [(θ 0),(θ 1)])]),(θ 1)]) (.app "inv" [(θ 0)])
      | change Decreases (.app "inv" [(.app "mult" [(.app "inv" [(θ 0)]),(θ 1)])]) (.app "mult" [(θ 0),(.app "inv" [(θ 1)])])
      | change Decreases (.app "mult" [(θ 0),(.app "mult" [(.app "inv" [(θ 0)]),(θ 1)])]) (θ 1)
      | change Decreases (.app "mult" [(.app "inv" [(θ 0)]),(.app "mult" [(.app "inv" [(θ 1)]),(θ 2)])]) (.app "mult" [(.app "inv" [(.app "mult" [(θ 0),(θ 1)])]),(θ 2)])
      | change Decreases (.app "mult" [(.app "inv" [(.app "mult" [(θ 0),(θ 1)])]),(.app "mult" [(θ 1),(θ 2)])]) (.app "mult" [(.app "inv" [(θ 0)]),(θ 2)])
    all_goals
      constructor
      · simp +decide only [WeightedNormalForm.weight,cost,if_false,if_true,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] <;> omega
      · simp (disch := first | decide +kernel | (simp only [List.length_cons,List.length_nil]; decide +kernel)) only
          [WeightedNormalForm.Well,builtPlus,isNat_plus_iff,builtApp,ordinary,List.forall_mem_cons,List.forall_mem_nil,and_true] <;> grind

theorem representative (x : V) : ∃ n : V, cls x.term = cls n.term ∧ Normal n.term := by
  obtain ⟨n,built,eq,normal⟩ := WeightedNormalForm.existsNormal laws x.term x.built
  exact ⟨⟨n,built⟩,Msg.cls_eq_iff.mpr eq,normal⟩

end iMessagePQ3.NormalForms
