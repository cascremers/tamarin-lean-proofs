import Distribution.examples.idbased.BP_PRECISE_IBE_toyExample.IbeChallengeKeys

namespace PreciseIBE
open Tamarin.Semantics
open Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def History.state (h : History) (f : GFact FV PV E) : Prop :=
  let q (j : Nat) := f.args[j]?.getD (Q (lit ""))
  match f.name with
  | "In" | "Out" | "K" => Visible h (q 0)
  | "IB_MasterPrivateKey" => q 0 = Q (lit "PKG") ∧
      (observed Bob h.first (q 1) []).scalar = 1 ∧ (observed Alice h.second (q 1) []).scalar = 1
  | "IB_Identity" => observed Bob h.first (q 2) = base 17 ∧ observed Alice h.second (q 2) = base 17 ∧
      (q 1 ≠ Bob → Public (observed Bob h.first (q 3))) ∧
      (q 1 ≠ Alice → Public (observed Alice h.second (q 3))) ∧ h.masks.bits (q 3) = Exposure.clear
  | "Secret" => h.masks.bits (q 0) = ones
  | "St_Alice_0" => h.masks.bits (q 3) = ones
  | _ => True

abbrev All {α : Type} (f : α → Prop) (xs : List α) := xs.foldr (fun x next => f x ∧ next) True
theorem all_iff {α : Type} {f : α → Prop} (xs : List α) : All f xs ↔ ∀ x ∈ xs, f x := by
  induction xs with
  | nil => simp [All]
  | cons x xs ih => simp only [All,List.foldr_cons,List.mem_cons,forall_eq_or_imp]; exact and_congr_right (fun _ => ih)

def Preserves (h : History) (r : Rule) : Prop := ∀ i σ, Fire h.ex i r σ → All h.state (r.inst E σ).premises →
    All h.state ((r.inst E σ).conclusions ++ (r.inst E σ).actions)

private theorem masterKey (h : History) : Preserves h (R 0) := by
  intro i σ fire _
  obtain ⟨a,b,_⟩ := h.tags fire "IBMasterPrivateKey" (.head _)
  exact ⟨⟨rfl,a,b⟩,visiblePair (publicValue h _) (publicValue h _),trivial,trivial⟩

private theorem identity (h : History) : Preserves h (R 1) := by
  intro i σ _ pre
  let k := F σ "IBMasterPrivateKey"
  have a : weight Bob h.first k = 1 := pre.1.2.1
  have b : weight Alice h.second k = 1 := pre.1.2.2
  have shareA : observed Bob h.first (Q (share k)) = base 17 := by rw [shareView,a]; rfl
  have shareB : observed Alice h.second (Q (share k)) = base 17 := by rw [shareView,b]; rfl
  exact ⟨⟨shareA,shareB,fun ne => privateUnused ne k,fun ne => privateUnused ne k,rfl⟩,trivial,trivial⟩

private theorem masterReveal (h : History) : Preserves h (R 2) := by
  intro i σ fire pre
  have ev := (fire.firingAt h.valid).action ((R 2).actions.getD 0 ⟨"",false,[]⟩) (.head _)
  change h.ex.trace.actionOccursAt (reveal "MASTER_KEY" (Q (V σ "PKG"))) _ at ev
  have name : Q (V σ "PKG") = Q (lit "PKG") := pre.1.1
  rw [name] at ev
  exact (h.noMaster _ ev).elim

private theorem userReveal (h : History) : Preserves h (R 3) := by
  intro i σ fire pre
  have ev := (fire.firingAt h.valid).action ((R 3).actions.getD 0 ⟨"",false,[]⟩) (.head _)
  change h.ex.trace.actionOccursAt (reveal "USER_KEY" (Q (V σ "A"))) _ at ev
  have nb : Q (V σ "A") ≠ Bob := fun eq => h.noBob _ (eq ▸ ev)
  have na (both : h.both = true) : Q (V σ "A") ≠ Alice := fun eq => h.noAlice both _ (eq ▸ ev)
  exact ⟨⟨⟨pre.1.2.2.1 nb,fun both => pre.1.2.2.2.1 (na both)⟩,pre.1.2.2.2.2⟩,trivial,trivial⟩

theorem freshKnowledge (h : History) : Preserves h freshKRule := by
  intro i σ fire _
  obtain ⟨a,b,c⟩ := h.tags fire "x" (.head _)
  exact ⟨⟨freshKeys fire "x" a b,c⟩,trivial⟩

abbrev requestBody (x : M) := tuple (lit "Alice") (tuple (lit "Bob") x)
abbrev responseBody (x : M) := tuple x (lit "response")
abbrev ciphertext (who mp eph body : M) := tuple (share eph) (mask (h2 (sessionPad who mp eph)) body)
abbrev decrypted (sk u v : M) := mask v (h2 (em sk u))
abbrev answer (sk u v : M) := right (right (decrypted sk u v))

private theorem request (h : History) : Preserves h (R 4) := by
  intro i σ fire pre
  let r := F σ "r"
  let c := F σ "challenge"
  let mp := V σ "Master_pk"
  have different : Q c ≠ Q r := (fire.firingAt h.valid).distinctFreshPremises (by decide +kernel) (.cons _ (.refl _))
  obtain ⟨ca,cb,cc⟩ := h.tags fire "challenge" (.tail _ (.head _))
  obtain ⟨ra,_,_⟩ := h.tags fire "r" (.tail _ (.tail _ (.head _)))
  change weight Bob h.first c = (if decide (Q r = Q c) then 1 else 0) at ca
  rw [decide_eq_false different.symm] at ca
  change h.masks.bits (Q c) = fun _ => decide (Q c = Q c) at cc
  rw [decide_eq_true rfl] at cc
  change weight Bob h.first r = (if decide (Q r = Q r) then 1 else 0) at ra
  rw [decide_eq_true rfl] at ra
  have ck : Keys h (Q c) := freshKeys fire "challenge" ca cb
  have bodyK := (publicValue h "Alice".toUTF8).1.pair ((publicValue h "Bob".toUTF8).1.pair ck)
  have root := padDegree Bob h.first (lit "Bob") mp r pre.1.1 rfl
  have marker : h.incoming (Q (sessionPad (lit "Bob") mp r)) = true := by
    change (observed Bob h.first _ []).point 28 = true
    rw [root,ra]; decide
  have bits : h.masks.bits (Q (mask (h2 (sessionPad (lit "Bob") mp r)) (requestBody c))) = Exposure.clear := by
    change combine (h.masks.bits (Q (h2 _))) (Exposure.branch Exposure.clear (Exposure.branch Exposure.clear (h.masks.bits (Q c)))) = _
    rw [h.masks.hashBits,cc]
    change combine (pad (h.incoming (Q (sessionPad (lit "Bob") mp r))) (h.outgoing (Q (sessionPad (lit "Bob") mp r)))) requestBits = Exposure.clear
    rw [marker]; exact selfMask _
  have visible := visiblePair (h := h) (x := share r) (y := mask (h2 (sessionPad (lit "Bob") mp r)) (requestBody c))
    ⟨Keys.share fire "r",rfl⟩ ⟨(hashKeys h _).mask bodyK,bits⟩
  exact ⟨visible,cc,cc,trivial,trivial⟩

private theorem hiddenResponse (a b : Bool) :
    (fun p => combine Exposure.clear (pad a b) (true::true::p)) = (fun _ => a) := by
  cases a <;> cases b <;> rfl

private theorem matchingPad (a : Bool) :
    pad false a = Exposure.branch (fun _ => a) Exposure.clear := by
  cases a
  · exact Exposure.branch_clear.symm
  · rfl

private theorem response (h : History) : Preserves h (R 5) := by
  intro i σ fire pre
  have on : h.both = true := by cases eq : h.both <;> first | rfl | exact (h.noResponse eq fire).elim
  let r := F σ "r"
  let mp := V σ "Master_pk"
  let sk := V σ "User_sk"
  let u := V σ "U"
  let v := V σ "V"
  let k := Q (em sk u)
  let a := h.incoming k
  let c := answer sk u v
  obtain ⟨_,rb,_⟩ := h.tags fire "r" (.tail _ (.tail _ (.head _)))
  change weight Alice h.second r = (if (decide (Q r = Q r) && h.incoming (decryptKey ((R 5).inst E σ))) then 1 else 0) at rb
  rw [decide_eq_true rfl,decryptBob] at rb
  have w : weight Alice h.second r = if a then 1 else 0 := rb
  have incoming : Visible h (Q (tuple u v)) := pre.2.1
  have packet := (visibleParts incoming).2
  have ck : Keys h (Q c) := (packet.1.mask (hashKeys h _)).right.right
  have cb : h.masks.bits (Q c) = fun _ => a := by
    change (fun p => combine (h.masks.bits (Q v)) (h.masks.bits (Q (h2 (em sk u)))) (true::true::p)) = _
    rw [packet.2,h.masks.hashBits]
    exact hiddenResponse ..
  let outKey := sessionPad (lit "Alice") mp r
  have unmarked : h.incoming (Q outKey) = false := padAbsent Bob h.first _ _ _ namesDistinct
  have selected : h.outgoing (Q outKey) = a := by
    have root := padDegree Alice h.second (lit "Alice") mp r pre.1.2.1 rfl
    change (h.both && (observed Alice h.second (Q (sessionPad (lit "Alice") mp r)) []).point 28) = a
    rw [on,root,w]
    cases a <;> decide
  have bits : h.masks.bits (Q (mask (h2 outKey) (responseBody c))) = Exposure.clear := by
    change combine (h.masks.bits (Q (h2 outKey))) (Exposure.branch (h.masks.bits (Q c)) Exposure.clear) = _
    rw [h.masks.hashBits,cb]
    change combine (pad (h.incoming (Q outKey)) (h.outgoing (Q outKey))) (Exposure.branch (fun _ => a) Exposure.clear) = _
    rw [unmarked,selected,matchingPad]
    exact selfMask _
  have visible := visiblePair (h := h) (x := share r) (y := mask (h2 outKey) (responseBody c))
    ⟨Keys.share fire "r",rfl⟩ ⟨(hashKeys h _).mask (ck.pair (publicValue h _).1),bits⟩
  exact ⟨visible,trivial,trivial,trivial⟩

theorem protocol (h : History) (r : Rule) (mem : r ∈ theory.rules) : Preserves h r := by
  have roles : theory.rules = [R 0,R 1,R 2,R 3,R 4,R 5,R 6] := rfl
  rw [roles] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact masterKey h
  · exact identity h
  · exact masterReveal h
  · exact userReveal h
  · exact request h
  · exact response h
  · exact fun _ _ _ _ => ⟨trivial,trivial,trivial,trivial⟩

end
end PreciseIBE
