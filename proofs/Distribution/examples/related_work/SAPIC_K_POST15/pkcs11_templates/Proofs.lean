import Distribution.examples.related_work.SAPIC_K_POST15.pkcs11_templates.Theory
import TamarinDyLean.ProtocolProofs.ExecutionInvariant
import TamarinDyLean.ProtocolProofs.EquationModel
import TamarinDyLean.ProtocolProofs.QuotientApplication

namespace PKCS11TemplatePolicy.Proofs
open Tamarin.Semantics Tamarin.Semantics.CausalPredecessor PKCS11TemplatePolicy
open Classical
noncomputable section

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

abbrev E := deep.sig.equations
abbrev C := MsgE FV PV E
abbrev M := Msg FV PV
abbrev Q : M → C := Msg.cls E
abbrev GS := GSubst FV PV
abbrev V (σ : GS) (s : String) : M := σ ⟨s, .msg⟩
abbrev F (σ : GS) (s : String) : M := σ ⟨s, .fresh⟩
abbrev P (σ : GS) (s : String) : M := σ ⟨s, .pub⟩
abbrev sym (s : String) : FunctionSymbolName := FunctionSymbolName.mk s
abbrev lit (s : String) : C := Q (.pub (PubConst.const s))
abbrev app (f : String) (xs : List C) : C := MsgE.applySym (sym f) xs
abbrev cpair (a b : C) : C := app "pair" [a, b]
abbrev csenc (m k : C) : C := app "senc" [m, k]
abbrev ckey (v : C) : C := app "key" [v]
abbrev ctem (v : C) : C := app "tem" [v]

abbrev Rules := deep.protocolAndDeductionRules
abbrev Exe := Execution FV PV E
abbrev Fire (ex : Exe) := Execution.Fired deep ex
abbrev Valid (ex : Exe) := ex.Valid deep.sig Rules
abbrev row (s : String) (xs : List C) : GFact FV PV E := ⟨s, false, xs⟩
abbrev field (i : Nat) (f : GFact FV PV E) : C := f.args[i]?.getD (lit "missing")

abbrev DR (n : Nat) (h : n < deep.rules.length := by decide) : Rule := deep.rules[n]'h
abbrev dpre (n k : Nat) (h1 : n < deep.rules.length := by decide)
    (h2 : k < (DR n h1).premises.length := by decide) : Fact TheoryTerm := (DR n h1).premises[k]'h2
abbrev dconc (n k : Nat) (h1 : n < deep.rules.length := by decide)
    (h2 : k < (DR n h1).conclusions.length := by decide) : Fact TheoryTerm := (DR n h1).conclusions[k]'h2
abbrev dact (n k : Nat) (h1 : n < deep.rules.length := by decide)
    (h2 : k < (DR n h1).actions.length := by decide) : Fact TheoryTerm := (DR n h1).actions[k]'h2

theorem Q_app (f : FunctionSymbolName) (xs : List M) :
    Q (.app f xs) = MsgE.applySym f (xs.map Q) :=
  Msg.cls_app f xs

theorem clean : Rules.all (fun r => r.conclusions.all (·.name != "Fr")) = true := by decide +kernel

theorem noFrConc : ∀ r ∈ Rules, ∀ f ∈ r.conclusions, f.name ≠ "Fr" := fun r hr f hf =>
  bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp clean r hr) f hf)

/-! ## Normal-form algebra for pairing, symmetric encryption, and PKCS#11 projections -/

inductive NF where
  | fresh (n : FV)
  | pub (p : PV)
  | app (f : String) (xs : List NF)

def nfOp (f : FunctionSymbolName) (xs : List NF) : NF :=
  match f.text, xs with
  | "fst", [.app "pair" [a, _]] => a
  | "snd", [.app "pair" [_, b]] => b
  | "key", [.app "pair" [a, _]] => a
  | "tem", [.app "pair" [_, b]] => b
  | "sdec", [.app "senc" [m, k], k'] =>
      if k = k' then m else .app "sdec" [.app "senc" [m, k], k']
  | "attwrap", [.app "pair" [x0, .app "pair" [_, .app "pair" [_, .app "pair" [_,
      .app "pair" [_, .app "pair" [_, .app "pair" [_, .app "pair" [_, .app "pair" [_, _]]]]]]]]]] => x0
  | "attunwrap", [.app "pair" [_, .app "pair" [x1, .app "pair" [_, .app "pair" [_,
      .app "pair" [_, .app "pair" [_, .app "pair" [_, .app "pair" [_, .app "pair" [_, _]]]]]]]]]] => x1
  | "attenc", [.app "pair" [_, .app "pair" [_, .app "pair" [x2, .app "pair" [_,
      .app "pair" [_, .app "pair" [_, .app "pair" [_, .app "pair" [_, .app "pair" [_, _]]]]]]]]]] => x2
  | "attdec", [.app "pair" [_, .app "pair" [_, .app "pair" [_, .app "pair" [x3,
      .app "pair" [_, .app "pair" [_, .app "pair" [_, .app "pair" [_, .app "pair" [_, _]]]]]]]]]] => x3
  | "attsens", [.app "pair" [_, .app "pair" [_, .app "pair" [_, .app "pair" [_,
      .app "pair" [x4, .app "pair" [_, .app "pair" [_, .app "pair" [_, .app "pair" [_, _]]]]]]]]]] => x4
  | "attextr", [.app "pair" [_, .app "pair" [_, .app "pair" [_, .app "pair" [_,
      .app "pair" [_, .app "pair" [x5, .app "pair" [_, .app "pair" [_, .app "pair" [_, _]]]]]]]]]] => x5
  | "atttrus", [.app "pair" [_, .app "pair" [_, .app "pair" [_, .app "pair" [_,
      .app "pair" [_, .app "pair" [_, .app "pair" [x6, .app "pair" [_, .app "pair" [_, _]]]]]]]]]] => x6
  | "attwwt", [.app "pair" [_, .app "pair" [_, .app "pair" [_, .app "pair" [_,
      .app "pair" [_, .app "pair" [_, .app "pair" [_, .app "pair" [x7, .app "pair" [_, _]]]]]]]]]] => x7
  | "attwt", [.app "pair" [_, .app "pair" [_, .app "pair" [_, .app "pair" [_,
      .app "pair" [_, .app "pair" [_, .app "pair" [_, .app "pair" [_, .app "pair" [x8, _]]]]]]]]]] => x8
  | "attut", [.app "pair" [_, .app "pair" [_, .app "pair" [_, .app "pair" [_,
      .app "pair" [_, .app "pair" [_, .app "pair" [_, .app "pair" [_, .app "pair" [_, x9]]]]]]]]]] => x9
  | s, xs => .app s xs

def nfModel : EquationModel FV PV NF := ⟨.fresh, .pub, nfOp⟩

theorem nfModel_respects : nfModel.Respects E := by
  intro e he σ
  repeat' first | exact (List.not_mem_nil he).elim | obtain rfl | he := List.mem_cons.mp he
  all_goals first | rfl | exact ite_eq_left_iff.mpr (fun h => absurd rfl h)

abbrev nf : C → NF := nfModel.onClass nfModel_respects

theorem lift_cls (xs : List C) : ∃ ts : List M, xs = ts.map Q := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons c cs ih =>
    obtain ⟨t, rfl⟩ := Quot.exists_rep c
    obtain ⟨ts, rfl⟩ := ih
    exact ⟨t :: ts, rfl⟩

theorem nf_applySym (f : FunctionSymbolName) (xs : List C) :
    nf (MsgE.applySym f xs) = nfOp f (xs.map nf) := by
  obtain ⟨ts, rfl⟩ := lift_cls xs
  rw [(Q_app f ts).symm]
  change nfOp f (nfModel.evalList ts) = nfOp f ((ts.map Q).map nf)
  rw [EquationModel.evalList_eq_map, List.map_map]
  rfl

theorem nf_app (f : String) (xs : List C) :
    nf (app f xs) = nfOp (sym f) (xs.map nf) :=
  nf_applySym (sym f) xs

theorem nf_pair (a b : C) : nf (cpair a b) = .app "pair" [nf a, nf b] := by
  rw [nf_app]; rfl

theorem nf_senc (m k : C) : nf (csenc m k) = .app "senc" [nf m, nf k] := by
  rw [nf_app]; rfl

theorem nf_key_pair (a b : C) : nf (ckey (cpair a b)) = nf a := by
  rw [nf_app]; simp [nf_pair, nfOp]

theorem nf_tem_pair (a b : C) : nf (ctem (cpair a b)) = nf b := by
  rw [nf_app]; simp [nf_pair, nfOp]

theorem nf_lit (s : String) : nf (lit s) = .pub s.toUTF8 := rfl
theorem nf_fresh (n : FV) : nf (Q (.fresh n)) = .fresh n := rfl
theorem nf_pub (p : PV) : nf (Q (.pub p)) = .pub p := rfl

theorem pub_ne {a b : String} (h : a.toUTF8 ≠ b.toUTF8) :
    NF.pub a.toUTF8 ≠ NF.pub b.toUTF8 := fun eq => h (NF.pub.inj eq)

/-! ## Attribute classification via normal-form projections -/

def HasAtts (x : C) (w u e d s ex tr wwt wt ut : String) : Prop :=
  nf (app "attwrap" [x]) = .pub w.toUTF8 ∧
  nf (app "attunwrap" [x]) = .pub u.toUTF8 ∧
  nf (app "attenc" [x]) = .pub e.toUTF8 ∧
  nf (app "attdec" [x]) = .pub d.toUTF8 ∧
  nf (app "attsens" [x]) = .pub s.toUTF8 ∧
  nf (app "attextr" [x]) = .pub ex.toUTF8 ∧
  nf (app "atttrus" [x]) = .pub tr.toUTF8 ∧
  nf (app "attwwt" [x]) = .pub wwt.toUTF8 ∧
  nf (app "attwt" [x]) = .pub wt.toUTF8 ∧
  nf (app "attut" [x]) = .pub ut.toUTF8

abbrev IsTrAtts (x : C) : Prop :=
  HasAtts x "on" "on" "off" "off" "on" "on" "on" "on" "usage" "usage"
abbrev IsUsAtts (x : C) : Prop :=
  HasAtts x "off" "off" "on" "on" "on" "on" "off" "on" "undef" "undef"
abbrev IsUntAtts (x : C) : Prop :=
  HasAtts x "off" "off" "on" "on" "off" "on" "off" "off" "undef" "undef"
abbrev AnyAtts (x : C) : Prop := IsTrAtts x ∨ IsUsAtts x ∨ IsUntAtts x

theorem hasAtts_tuple (w u e d s ex tr wwt wt ut : String) :
    HasAtts (cpair (lit w) (cpair (lit u) (cpair (lit e) (cpair (lit d)
      (cpair (lit s) (cpair (lit ex) (cpair (lit tr) (cpair (lit wwt)
        (cpair (lit wt) (lit ut)))))))))) w u e d s ex tr wwt wt ut := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [nf_app]; simp [nf_pair, nf_lit, nfOp])

/-! ## Secret key classification and secrecy invariant on NF -/

def trKey (ex : Exe) (f : FV) : Prop :=
  ∃ i σ, Fire ex i (DR 13) σ ∧ Q (V σ "k") = Q (.fresh f) ∧ IsTrAtts (Q (V σ "atts"))

def usKey (ex : Exe) (f : FV) : Prop :=
  ∃ i σ, Fire ex i (DR 13) σ ∧ Q (V σ "k") = Q (.fresh f) ∧ IsUsAtts (Q (V σ "atts"))

def isFreshPred (P : FV → Prop) : NF → Prop
  | .fresh f => P f
  | _ => False

abbrev IsTrNF (ex : Exe) : NF → Prop := isFreshPred (trKey ex)
abbrev IsUsNF (ex : Exe) : NF → Prop := isFreshPred (usKey ex)

def safeNF (isTr isUs : FV → Prop) : NF → Prop
  | .fresh f => ¬ isTr f ∧ ¬ isUs f
  | .pub _ => True
  | .app s xs =>
    if s = "senc" then
      match xs with
      | [] => True
      | [a] => safeNF isTr isUs a
      | [m, k] =>
        match k with
        | .fresh f =>
            (isTr f ∧ (safeNF isTr isUs m ∨ ∃ g, m = .fresh g ∧ isUs g)) ∨
            (isUs f ∧ safeNF isTr isUs m) ∨
            (safeNF isTr isUs m ∧ ¬ isTr f ∧ ¬ isUs f)
        | .pub _ => safeNF isTr isUs m
        | .app g ys => safeNF isTr isUs m ∧ safeNF isTr isUs (.app g ys)
      | a :: b :: c :: rest => ∀ x ∈ a :: b :: c :: rest, safeNF isTr isUs x
    else ∀ x ∈ xs, safeNF isTr isUs x

abbrev Safe (ex : Exe) (c : C) : Prop := safeNF (trKey ex) (usKey ex) (nf c)

theorem safeNF_fresh {isTr isUs : FV → Prop} {f : FV} :
    safeNF isTr isUs (.fresh f) ↔ ¬ isTr f ∧ ¬ isUs f := by
  unfold safeNF; rfl

theorem safeNF_pub {isTr isUs : FV → Prop} {p : PV} :
    safeNF isTr isUs (.pub p) := by
  unfold safeNF; trivial

theorem safeNF_app_other {isTr isUs : FV → Prop} {s : String} {xs : List NF}
    (hs : s ≠ "senc") : safeNF isTr isUs (.app s xs) ↔ ∀ x ∈ xs, safeNF isTr isUs x := by
  conv => lhs; unfold safeNF
  simp only [hs, ↓reduceIte]

theorem safeNF_pair {isTr isUs : FV → Prop} {a b : NF} :
    safeNF isTr isUs (.app "pair" [a, b]) ↔ safeNF isTr isUs a ∧ safeNF isTr isUs b := by
  rw [safeNF_app_other (by decide)]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]

theorem safeNF_senc_fresh {isTr isUs : FV → Prop} {m : NF} {f : FV} :
    safeNF isTr isUs (.app "senc" [m, .fresh f]) ↔
      (isTr f ∧ (safeNF isTr isUs m ∨ ∃ g, m = .fresh g ∧ isUs g)) ∨
      (isUs f ∧ safeNF isTr isUs m) ∨
      (safeNF isTr isUs m ∧ ¬ isTr f ∧ ¬ isUs f) := by
  conv => lhs; unfold safeNF
  simp only [↓reduceIte]

theorem safeNF_senc_pub {isTr isUs : FV → Prop} {m : NF} {p : PV} :
    safeNF isTr isUs (.app "senc" [m, .pub p]) ↔ safeNF isTr isUs m ∧ safeNF isTr isUs (.pub p) := by
  conv => lhs; unfold safeNF
  simp only [↓reduceIte, safeNF_pub, and_true]

theorem safeNF_senc_app {isTr isUs : FV → Prop} {m : NF} {g : String} {ys : List NF} :
    safeNF isTr isUs (.app "senc" [m, .app g ys]) ↔ safeNF isTr isUs m ∧ safeNF isTr isUs (.app g ys) := by
  conv => lhs; unfold safeNF
  simp only [↓reduceIte]

theorem safeNF_senc_mk {isTr isUs : FV → Prop} {m k : NF}
    (hm : safeNF isTr isUs m) (hk : safeNF isTr isUs k) :
    safeNF isTr isUs (.app "senc" [m, k]) := by
  cases k with
  | fresh f =>
    rw [safeNF_senc_fresh]
    rw [safeNF_fresh] at hk
    exact .inr (.inr ⟨hm, hk.1, hk.2⟩)
  | pub p => exact safeNF_senc_pub.mpr ⟨hm, hk⟩
  | app g ys => exact safeNF_senc_app.mpr ⟨hm, hk⟩

theorem safeNF_senc_tr {isTr isUs : FV → Prop} {m k : NF}
    (hk : isFreshPred isTr k)
    (hm : safeNF isTr isUs m ∨ ∃ g, m = .fresh g ∧ isUs g) :
    safeNF isTr isUs (.app "senc" [m, k]) := by
  cases k with
  | fresh f => exact safeNF_senc_fresh.mpr (.inl ⟨hk, hm⟩)
  | pub _ => exact hk.elim
  | app _ _ => exact hk.elim

theorem safeNF_senc_us {isTr isUs : FV → Prop} {m k : NF}
    (hk : isFreshPred isUs k)
    (hm : safeNF isTr isUs m) :
    safeNF isTr isUs (.app "senc" [m, k]) := by
  cases k with
  | fresh f => exact safeNF_senc_fresh.mpr (.inr (.inl ⟨hk, hm⟩))
  | pub _ => exact hk.elim
  | app _ _ => exact hk.elim

theorem safeNF_of_senc_not_tr {isTr isUs : FV → Prop} {m k : NF}
    (h : safeNF isTr isUs (.app "senc" [m, k]))
    (hnt : ¬ isFreshPred isTr k) :
    safeNF isTr isUs m := by
  cases k with
  | fresh f =>
    rcases safeNF_senc_fresh.mp h with ⟨htr, _⟩ | ⟨_, hm⟩ | ⟨hm, _, _⟩
    · exact (hnt htr).elim
    · exact hm
    · exact hm
  | pub _ => exact (safeNF_senc_pub.mp h).1
  | app _ _ => exact (safeNF_senc_app.mp h).1

theorem safeNF_or_us_of_senc_tr {isTr isUs : FV → Prop} {m k : NF}
    (h : safeNF isTr isUs (.app "senc" [m, k]))
    (htr : isFreshPred isTr k) :
    safeNF isTr isUs m ∨ isFreshPred isUs m := by
  cases k with
  | fresh f =>
    rcases safeNF_senc_fresh.mp h with ⟨_, hm | ⟨g, rfl, hus⟩⟩ | ⟨_, hm⟩ | ⟨hm, _, _⟩
    · exact .inl hm
    · exact .inr hus
    · exact .inl hm
    · exact .inl hm
  | pub _ => exact htr.elim
  | app _ _ => exact htr.elim

theorem safeNF_of_senc_safe_key {isTr isUs : FV → Prop} {m k : NF}
    (h : safeNF isTr isUs (.app "senc" [m, k])) (hk : safeNF isTr isUs k) :
    safeNF isTr isUs m := by
  apply safeNF_of_senc_not_tr h
  cases k with
  | fresh f => exact (safeNF_fresh.mp hk).1
  | pub _ => exact id
  | app _ _ => exact id

theorem safeNF_proj {isTr isUs : FV → Prop} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : NF}
    (h : safeNF isTr isUs (.app "pair" [x0, .app "pair" [x1, .app "pair" [x2, .app "pair" [x3,
      .app "pair" [x4, .app "pair" [x5, .app "pair" [x6, .app "pair" [x7, .app "pair" [x8, x9]]]]]]]]])) :
    safeNF isTr isUs x0 ∧ safeNF isTr isUs x1 ∧ safeNF isTr isUs x2 ∧ safeNF isTr isUs x3 ∧
    safeNF isTr isUs x4 ∧ safeNF isTr isUs x5 ∧ safeNF isTr isUs x6 ∧ safeNF isTr isUs x7 ∧
    safeNF isTr isUs x8 ∧ safeNF isTr isUs x9 := by
  simp only [safeNF_pair] at h
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

theorem safeNF_app_any {isTr isUs : FV → Prop} (s : String) (xs : List NF)
    (h : ∀ x ∈ xs, safeNF isTr isUs x) : safeNF isTr isUs (.app s xs) := by
  by_cases hs : s = "senc"
  · subst hs
    cases xs with
    | nil => unfold safeNF; simp only [↓reduceIte]
    | cons a t =>
      cases t with
      | nil => unfold safeNF; simp only [↓reduceIte]; exact h a (.head _)
      | cons b t2 =>
        cases t2 with
        | nil => exact safeNF_senc_mk (h a (.head _)) (h b (.tail _ (.head _)))
        | cons c t3 => unfold safeNF; simp only [↓reduceIte]; exact h
  · exact (safeNF_app_other hs).mpr h

theorem safeNF_nfOp {isTr isUs : FV → Prop} (f : FunctionSymbolName) (xs : List NF)
    (h : ∀ x ∈ xs, safeNF isTr isUs x) : safeNF isTr isUs (nfOp f xs) := by
  unfold nfOp
  split
  · exact (safeNF_pair.mp (h _ (.head _))).1
  · exact (safeNF_pair.mp (h _ (.head _))).2
  · exact (safeNF_pair.mp (h _ (.head _))).1
  · exact (safeNF_pair.mp (h _ (.head _))).2
  · rename_i m k k' _
    by_cases hk : k = k'
    · subst hk; simp only [↓reduceIte]
      exact safeNF_of_senc_safe_key (h _ (.head _)) (h _ (.tail _ (.head _)))
    · simp only [hk, ↓reduceIte]
      exact safeNF_app_any "sdec" _ (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> exact h _ (by simp))
  · exact (safeNF_proj (h _ (.head _))).1
  · exact (safeNF_proj (h _ (.head _))).2.1
  · exact (safeNF_proj (h _ (.head _))).2.2.1
  · exact (safeNF_proj (h _ (.head _))).2.2.2.1
  · exact (safeNF_proj (h _ (.head _))).2.2.2.2.1
  · exact (safeNF_proj (h _ (.head _))).2.2.2.2.2.1
  · exact (safeNF_proj (h _ (.head _))).2.2.2.2.2.2.1
  · exact (safeNF_proj (h _ (.head _))).2.2.2.2.2.2.2.1
  · exact (safeNF_proj (h _ (.head _))).2.2.2.2.2.2.2.2.1
  · exact (safeNF_proj (h _ (.head _))).2.2.2.2.2.2.2.2.2
  · exact safeNF_app_any _ _ h

/-! ## Freshness uniqueness helpers for DR 13 (`new_k`) -/

theorem fr13_prem (σ : GS) :
    ⟨"Fr", false, [Q (V σ "k")]⟩ ∈ ((DR 13).inst E σ).premises :=
  List.mem_map_of_mem (f := Fact.inst E σ) (List.getElem_mem (l := (DR 13).premises) (n := 1) (by decide))

theorem fr13_unique {ex : Exe} (valid : Valid ex) {i j : Nat} {σ τ : GS} {f : FV}
    (fi : Fire ex i (DR 13) σ) (fj : Fire ex j (DR 13) τ)
    (hi : Q (V σ "k") = Q (.fresh f)) (hj : Q (V τ "k") = Q (.fresh f)) :
    Q (V σ "atts") = Q (V τ "atts") := by
  have pi : ⟨"Fr", false, [Q (.fresh f)]⟩ ∈ (ex.seq[i]'fi.within).1.premises := by
    rw [fi.same, ← hi]; exact fr13_prem σ
  have pj : ⟨"Fr", false, [Q (.fresh f)]⟩ ∈ (ex.seq[j]'fj.within).1.premises := by
    rw [fj.same, ← hj]; exact fr13_prem τ
  obtain rfl := ex.fresh_consumers_unique valid noFrConc (Q (.fresh f)) fi.within fj.within pi pj
  have heq : (DR 13).inst E σ = (DR 13).inst E τ := fi.same.symm.trans fj.same
  have hc : ((DR 13).inst E σ).conclusions[0]?.map (field 1) =
      ((DR 13).inst E τ).conclusions[0]?.map (field 1) :=
    congrArg (fun r => r.conclusions[0]?.map (field 1)) heq
  change some (Q (V σ "atts")) = some (Q (V τ "atts")) at hc
  exact Option.some.inj hc

theorem not_key_of_other_fr {ex : Exe} (valid : Valid ex) {i : Nat} {r : Rule} {σ : GS} {f : FV}
    (fi : Fire ex i r σ) (hfr : ⟨"Fr", false, [Q (.fresh f)]⟩ ∈ (r.inst E σ).premises)
    (hne : r.conclusions[0]?.map (·.name) ≠ some "State_01111111111111") :
    ¬ trKey ex f ∧ ¬ usKey ex f := by
  have pi : ⟨"Fr", false, [Q (.fresh f)]⟩ ∈ (ex.seq[i]'fi.within).1.premises := fi.same ▸ hfr
  have hname : r.conclusions[0]?.map (·.name) = (r.inst E σ).conclusions[0]?.map (·.name) := by
    cases hr : r.conclusions <;> simp [Rule.inst, Fact.inst, hr]
  have hkill : ∀ j τ (fj : Fire ex j (DR 13) τ), Q (V τ "k") = Q (.fresh f) → False := by
    intro j τ fj hj
    have pj : ⟨"Fr", false, [Q (.fresh f)]⟩ ∈ (ex.seq[j]'fj.within).1.premises := by
      rw [fj.same, ← hj]; exact fr13_prem τ
    obtain rfl := ex.fresh_consumers_unique valid noFrConc (Q (.fresh f)) fi.within fj.within pi pj
    have heq := congrArg (fun x => x.conclusions[0]?.map (·.name)) (fi.same.symm.trans fj.same)
    have hname13 : ((DR 13).inst E τ).conclusions[0]?.map (·.name) = some "State_01111111111111" := rfl
    exact hne (hname.trans (heq.trans hname13))
  exact ⟨fun ⟨j, τ, fj, hj, _⟩ => hkill j τ fj hj, fun ⟨j, τ, fj, hj, _⟩ => hkill j τ fj hj⟩

theorem tr_not_us {ex : Exe} (valid : Valid ex) {f : FV} (htr : trKey ex f) (hus : usKey ex f) : False := by
  obtain ⟨i, σ, fi, hi, ha⟩ := htr
  obtain ⟨j, τ, fj, hj, hb⟩ := hus
  have eq := fr13_unique valid fi fj hi hj
  rw [eq] at ha
  exact pub_ne (by decide) (ha.1.symm.trans hb.1)

theorem not_tr_of_safe {ex : Exe} {x : NF} (hs : safeNF (trKey ex) (usKey ex) x) : ¬ IsTrNF ex x := by
  cases x with
  | fresh f => exact (safeNF_fresh.mp hs).1
  | pub _ => exact id
  | app _ _ => exact id

theorem not_tr_of_us {ex : Exe} (valid : Valid ex) {x : NF} (hu : IsUsNF ex x) : ¬ IsTrNF ex x := by
  cases x with
  | fresh f => exact fun h => tr_not_us valid h hu
  | pub _ => exact hu.elim
  | app _ _ => exact hu.elim

/-! ## Restriction unpacking helpers -/

theorem built_pub (s : String) : Msg.Built deep.sig (.pub (PubConst.const s) : M) := .pub _

theorem built_app1 (f : String) (hf : deep.sig.hasSym (sym f) 1 = true)
    {a : M} (ha : Msg.Built deep.sig a) : Msg.Built deep.sig (.app (sym f) [a]) :=
  .app _ _ hf fun x hx => by simp at hx; subst hx; exact ha

theorem hasSym_pair : deep.sig.hasSym (sym "pair") 2 = true := by decide

theorem built_pair {a b : M} (ha : Msg.Built deep.sig a) (hb : Msg.Built deep.sig b) :
    Msg.Built deep.sig (.app (sym "pair") [a, b]) :=
  .app _ _ hasSym_pair fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption

theorem action_occurs {ex : Exe} {i : Nat} (hi : i < ex.seq.length) {f : GFact FV PV E}
    (hact : f ∈ (ex.seq[i]'hi).1.actions) :
    ex.trace.actionOccursAt f ((i + 1 : Nat) : Rat) := by
  have hlen : (traceOf ex.seq).length = ex.seq.length := traceOf_length ex.seq
  refine ⟨i + 1, rfl, ⟨by omega, ?_⟩, ?_⟩
  · change i + 1 ≤ (traceOf ex.seq).length; omega
  · exact (traceOf_at ex.seq (by omega) (by omega) _).mpr hact

theorem set_in_earlier {ex : Exe} (adm : deep.Admits ex.trace)
    (θ : Valuation FV PV) (sorted : θ.RespectsSorts deep.sig)
    {i : Nat} (hi : i < ex.seq.length) {x y : M} (hx : Msg.Built deep.sig x) (hy : Msg.Built deep.sig y)
    (hact : row "IsIn" [Q x, Q y] ∈ (ex.seq[i]'hi).1.actions) :
    ∃ j, ∃ hj : j < ex.seq.length, j < i ∧ row "Insert" [Q x, Q y] ∈ (ex.seq[j]'hj).1.actions := by
  have hm := adm deep.restrictions[1] (List.getElem_mem (l := deep.restrictions) (n := 1) (by decide)) θ sorted
  have htr := action_occurs hi hact
  change Sat deep.sig ex.trace θ set_in.deep at hm
  simp only [set_in.deep, Sat, Fact.inst, Term.inst, Term.subst,
    Valuation.updMsg, Valuation.updTime, List.map_cons, List.map_nil] at hm
  have hex := hm x hx y hy ((i + 1 : Nat) : Rat) (by simpa using htr)
  rcases hex with ⟨t2, ins, lt, _⟩
  have ins' : ex.trace.actionOccursAt (row "Insert" [Q x, Q y]) t2 := by simpa using ins
  have lt' : t2 < ((i + 1 : Nat) : Rat) := by simpa using lt
  obtain ⟨k, rfl, ⟨kpos, klen⟩, kact⟩ := ins'
  have klt : k < i + 1 := by exact_mod_cast lt'
  have hle : k ≤ ex.seq.length := by simpa [Execution.trace, traceOf_length] using klen
  refine ⟨k - 1, by omega, by omega, (traceOf_at ex.seq kpos hle _).mp kact⟩

theorem pred_eq_of {ex : Exe} (adm : deep.Admits ex.trace)
    (θ : Valuation FV PV) (sorted : θ.RespectsSorts deep.sig)
    {i : Nat} (hi : i < ex.seq.length) {a b : M} (ha : Msg.Built deep.sig a) (hb : Msg.Built deep.sig b)
    (hact : row "Pred_eq" [Q a, Q b] ∈ (ex.seq[i]'hi).1.actions) :
    Q a = Q b := by
  have hm := adm deep.restrictions[4] (List.getElem_mem (l := deep.restrictions) (n := 4) (by decide)) θ sorted
  have htr := action_occurs hi hact
  change Sat deep.sig ex.trace θ predicate_eq.deep at hm
  simp only [predicate_eq.deep, Sat, Fact.inst, Term.inst, Term.subst,
    Valuation.updMsg, Valuation.updTime, List.map_cons, List.map_nil] at hm
  have h := hm ((i + 1 : Nat) : Rat) a ha b hb (by simpa using htr)
  exact Msg.cls_eq_iff.mpr (by simpa using h)

theorem pred_can_encrypt_of {ex : Exe} (adm : deep.Admits ex.trace)
    (θ : Valuation FV PV) (sorted : θ.RespectsSorts deep.sig)
    {i : Nat} (hi : i < ex.seq.length) {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : M}
    (h0 : Msg.Built deep.sig x0) (h1 : Msg.Built deep.sig x1) (h2 : Msg.Built deep.sig x2)
    (h3 : Msg.Built deep.sig x3) (h4 : Msg.Built deep.sig x4) (h5 : Msg.Built deep.sig x5)
    (h6 : Msg.Built deep.sig x6) (h7 : Msg.Built deep.sig x7) (h8 : Msg.Built deep.sig x8)
    (h9 : Msg.Built deep.sig x9)
    (hact : row "Pred_can_encrypt" [Q x0, Q x1, Q x2, Q x3, Q x4, Q x5, Q x6, Q x7, Q x8, Q x9] ∈ (ex.seq[i]'hi).1.actions) :
    Q x2 = lit "on" := by
  have hm := adm deep.restrictions[8] (List.getElem_mem (l := deep.restrictions) (n := 8) (by decide)) θ sorted
  have htr := action_occurs hi hact
  change Sat deep.sig ex.trace θ predicate10.deep at hm
  simp only [predicate10.deep, Sat, Fact.inst, Term.inst, Term.subst,
    Valuation.updMsg, Valuation.updTime, List.map_cons, List.map_nil] at hm
  have h := hm ((i + 1 : Nat) : Rat) x0 h0 x1 h1 x2 h2 x3 h3 x4 h4 x5 h5 x6 h6 x7 h7 x8 h8 x9 h9 (by simpa using htr)
  exact Msg.cls_eq_iff.mpr (by simpa using h)

theorem pred_can_decrypt_of {ex : Exe} (adm : deep.Admits ex.trace)
    (θ : Valuation FV PV) (sorted : θ.RespectsSorts deep.sig)
    {i : Nat} (hi : i < ex.seq.length) {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : M}
    (h0 : Msg.Built deep.sig x0) (h1 : Msg.Built deep.sig x1) (h2 : Msg.Built deep.sig x2)
    (h3 : Msg.Built deep.sig x3) (h4 : Msg.Built deep.sig x4) (h5 : Msg.Built deep.sig x5)
    (h6 : Msg.Built deep.sig x6) (h7 : Msg.Built deep.sig x7) (h8 : Msg.Built deep.sig x8)
    (h9 : Msg.Built deep.sig x9)
    (hact : row "Pred_can_decrypt" [Q x0, Q x1, Q x2, Q x3, Q x4, Q x5, Q x6, Q x7, Q x8, Q x9] ∈ (ex.seq[i]'hi).1.actions) :
    Q x3 = lit "on" := by
  have hm := adm deep.restrictions[10] (List.getElem_mem (l := deep.restrictions) (n := 10) (by decide)) θ sorted
  have htr := action_occurs hi hact
  change Sat deep.sig ex.trace θ predicate8.deep at hm
  simp only [predicate8.deep, Sat, Fact.inst, Term.inst, Term.subst,
    Valuation.updMsg, Valuation.updTime, List.map_cons, List.map_nil] at hm
  have h := hm ((i + 1 : Nat) : Rat) x0 h0 x1 h1 x2 h2 x3 h3 x4 h4 x5 h5 x6 h6 x7 h7 x8 h8 x9 h9 (by simpa using htr)
  exact Msg.cls_eq_iff.mpr (by simpa using h)

theorem pred_can_wrap_of {ex : Exe} (adm : deep.Admits ex.trace)
    (θ : Valuation FV PV) (sorted : θ.RespectsSorts deep.sig)
    {i : Nat} (hi : i < ex.seq.length)
    {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 : M}
    (hx0 : Msg.Built deep.sig x0) (hx1 : Msg.Built deep.sig x1) (hx2 : Msg.Built deep.sig x2)
    (hx3 : Msg.Built deep.sig x3) (hx4 : Msg.Built deep.sig x4) (hx5 : Msg.Built deep.sig x5)
    (hx6 : Msg.Built deep.sig x6) (hx7 : Msg.Built deep.sig x7) (hx8 : Msg.Built deep.sig x8)
    (hx9 : Msg.Built deep.sig x9)
    (hy0 : Msg.Built deep.sig y0) (hy1 : Msg.Built deep.sig y1) (hy2 : Msg.Built deep.sig y2)
    (hy3 : Msg.Built deep.sig y3) (hy4 : Msg.Built deep.sig y4) (hy5 : Msg.Built deep.sig y5)
    (hy6 : Msg.Built deep.sig y6) (hy7 : Msg.Built deep.sig y7) (hy8 : Msg.Built deep.sig y8)
    (hy9 : Msg.Built deep.sig y9)
    (hact : row "Pred_can_wrap" [Q x0, Q x1, Q x2, Q x3, Q x4, Q x5, Q x6, Q x7, Q x8, Q x9,
      Q y0, Q y1, Q y2, Q y3, Q y4, Q y5, Q y6, Q y7, Q y8, Q y9] ∈ (ex.seq[i]'hi).1.actions) :
    Q x0 = lit "on" := by
  have hm := adm deep.restrictions[12] (List.getElem_mem (l := deep.restrictions) (n := 12) (by decide)) θ sorted
  have htr := action_occurs hi hact
  change Sat deep.sig ex.trace θ predicate6.deep at hm
  simp only [predicate6.deep, Sat, Fact.inst, Term.inst, Term.subst,
    Valuation.updMsg, Valuation.updTime, List.map_cons, List.map_nil] at hm
  have h := (hm ((i + 1 : Nat) : Rat) x0 hx0 x1 hx1 x2 hx2 x3 hx3 x4 hx4 x5 hx5 x6 hx6 x7 hx7 x8 hx8 x9 hx9
    y0 hy0 y1 hy1 y2 hy2 y3 hy3 y4 hy4 y5 hy5 y6 hy6 y7 hy7 y8 hy8 y9 hy9 (by simpa using htr)).1.1
  exact Msg.cls_eq_iff.mpr (by simpa using h)

theorem pred_can_unwrap_of {ex : Exe} (adm : deep.Admits ex.trace)
    (θ : Valuation FV PV) (sorted : θ.RespectsSorts deep.sig)
    {i : Nat} (hi : i < ex.seq.length) {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : M}
    (h0 : Msg.Built deep.sig x0) (h1 : Msg.Built deep.sig x1) (h2 : Msg.Built deep.sig x2)
    (h3 : Msg.Built deep.sig x3) (h4 : Msg.Built deep.sig x4) (h5 : Msg.Built deep.sig x5)
    (h6 : Msg.Built deep.sig x6) (h7 : Msg.Built deep.sig x7) (h8 : Msg.Built deep.sig x8)
    (h9 : Msg.Built deep.sig x9)
    (hact : row "Pred_can_unwrap" [Q x0, Q x1, Q x2, Q x3, Q x4, Q x5, Q x6, Q x7, Q x8, Q x9] ∈ (ex.seq[i]'hi).1.actions) :
    Q x1 = lit "on" := by
  have hm := adm deep.restrictions[14] (List.getElem_mem (l := deep.restrictions) (n := 14) (by decide)) θ sorted
  have htr := action_occurs hi hact
  change Sat deep.sig ex.trace θ predicate4.deep at hm
  simp only [predicate4.deep, Sat, Fact.inst, Term.inst, Term.subst,
    Valuation.updMsg, Valuation.updTime, List.map_cons, List.map_nil] at hm
  have h := hm ((i + 1 : Nat) : Rat) x0 h0 x1 h1 x2 h2 x3 h3 x4 h4 x5 h5 x6 h6 x7 h7 x8 h8 x9 h9 (by simpa using htr)
  exact Msg.cls_eq_iff.mpr (by simpa using h)

theorem pred_can_get_keyvalue_of {ex : Exe} (adm : deep.Admits ex.trace)
    (θ : Valuation FV PV) (sorted : θ.RespectsSorts deep.sig)
    {i : Nat} (hi : i < ex.seq.length) {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : M}
    (h0 : Msg.Built deep.sig x0) (h1 : Msg.Built deep.sig x1) (h2 : Msg.Built deep.sig x2)
    (h3 : Msg.Built deep.sig x3) (h4 : Msg.Built deep.sig x4) (h5 : Msg.Built deep.sig x5)
    (h6 : Msg.Built deep.sig x6) (h7 : Msg.Built deep.sig x7) (h8 : Msg.Built deep.sig x8)
    (h9 : Msg.Built deep.sig x9)
    (hact : row "Pred_can_get_keyvalue" [Q x0, Q x1, Q x2, Q x3, Q x4, Q x5, Q x6, Q x7, Q x8, Q x9] ∈ (ex.seq[i]'hi).1.actions) :
    Q x4 = lit "off" := by
  have hm := adm deep.restrictions[16] (List.getElem_mem (l := deep.restrictions) (n := 16) (by decide)) θ sorted
  have htr := action_occurs hi hact
  change Sat deep.sig ex.trace θ predicate2.deep at hm
  simp only [predicate2.deep, Sat, Fact.inst, Term.inst, Term.subst,
    Valuation.updMsg, Valuation.updTime, List.map_cons, List.map_nil] at hm
  have h := hm ((i + 1 : Nat) : Rat) x0 h0 x1 h1 x2 h2 x3 h3 x4 h4 x5 h5 x6 h6 x7 h7 x8 h8 x9 h9 (by simpa using htr)
  exact Msg.cls_eq_iff.mpr (by simpa using h)

theorem pred_permits_of {ex : Exe} (adm : deep.Admits ex.trace)
    (θ : Valuation FV PV) (sorted : θ.RespectsSorts deep.sig)
    {i : Nat} (hi : i < ex.seq.length) {t a : M} (ht : Msg.Built deep.sig t) (ha : Msg.Built deep.sig a)
    (hact : row "Pred_permits"
      [Q (.app (sym "attwrap") [t]), Q (.app (sym "attunwrap") [t]), Q (.app (sym "attenc") [t]),
       Q (.app (sym "attdec") [t]), Q (.app (sym "attsens") [t]), Q (.app (sym "attextr") [t]),
       Q (.app (sym "atttrus") [t]), Q (.app (sym "attwwt") [t]), Q (.app (sym "attwt") [t]),
       Q (.app (sym "attut") [t]),
       Q (.app (sym "attwrap") [a]), Q (.app (sym "attunwrap") [a]), Q (.app (sym "attenc") [a]),
       Q (.app (sym "attdec") [a]), Q (.app (sym "attsens") [a]), Q (.app (sym "attextr") [a]),
       Q (.app (sym "atttrus") [a]), Q (.app (sym "attwwt") [a]), Q (.app (sym "attwt") [a]),
       Q (.app (sym "attut") [a])] ∈ (ex.seq[i]'hi).1.actions) :
    ∀ w u e d s ex' tr wwt wt ut, HasAtts (Q t) w u e d s ex' tr wwt wt ut → HasAtts (Q a) w u e d s ex' tr wwt wt ut := by
  have hm := adm deep.restrictions[18] (List.getElem_mem (l := deep.restrictions) (n := 18) (by decide)) θ sorted
  have htr := action_occurs hi hact
  change Sat deep.sig ex.trace θ predicate0.deep at hm
  simp only [predicate0.deep, Sat, Fact.inst, Term.inst, Term.subst,
    Valuation.updMsg, Valuation.updTime, List.map_cons, List.map_nil] at hm
  have hres := hm ((i + 1 : Nat) : Rat)
    (.app (sym "attwrap") [t]) (built_app1 "attwrap" (by decide) ht)
    (.app (sym "attunwrap") [t]) (built_app1 "attunwrap" (by decide) ht)
    (.app (sym "attenc") [t]) (built_app1 "attenc" (by decide) ht)
    (.app (sym "attdec") [t]) (built_app1 "attdec" (by decide) ht)
    (.app (sym "attsens") [t]) (built_app1 "attsens" (by decide) ht)
    (.app (sym "attextr") [t]) (built_app1 "attextr" (by decide) ht)
    (.app (sym "atttrus") [t]) (built_app1 "atttrus" (by decide) ht)
    (.app (sym "attwwt") [t]) (built_app1 "attwwt" (by decide) ht)
    (.app (sym "attwt") [t]) (built_app1 "attwt" (by decide) ht)
    (.app (sym "attut") [t]) (built_app1 "attut" (by decide) ht)
    (.app (sym "attwrap") [a]) (built_app1 "attwrap" (by decide) ha)
    (.app (sym "attunwrap") [a]) (built_app1 "attunwrap" (by decide) ha)
    (.app (sym "attenc") [a]) (built_app1 "attenc" (by decide) ha)
    (.app (sym "attdec") [a]) (built_app1 "attdec" (by decide) ha)
    (.app (sym "attsens") [a]) (built_app1 "attsens" (by decide) ha)
    (.app (sym "attextr") [a]) (built_app1 "attextr" (by decide) ha)
    (.app (sym "atttrus") [a]) (built_app1 "atttrus" (by decide) ha)
    (.app (sym "attwwt") [a]) (built_app1 "attwwt" (by decide) ha)
    (.app (sym "attwt") [a]) (built_app1 "attwt" (by decide) ha)
    (.app (sym "attut") [a]) (built_app1 "attut" (by decide) ha) (by simpa using htr)
  rcases hres with ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩
  intro w u e d s ex' tr wwt wt ut ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have c0 : app "attwrap" [Q t] = app "attwrap" [Q a] := by simpa [Q_app] using Msg.cls_eq_iff.mpr e0
  have c1 : app "attunwrap" [Q t] = app "attunwrap" [Q a] := by simpa [Q_app] using Msg.cls_eq_iff.mpr e1
  have c2 : app "attenc" [Q t] = app "attenc" [Q a] := by simpa [Q_app] using Msg.cls_eq_iff.mpr e2
  have c3 : app "attdec" [Q t] = app "attdec" [Q a] := by simpa [Q_app] using Msg.cls_eq_iff.mpr e3
  have c4 : app "attsens" [Q t] = app "attsens" [Q a] := by simpa [Q_app] using Msg.cls_eq_iff.mpr e4
  have c5 : app "attextr" [Q t] = app "attextr" [Q a] := by simpa [Q_app] using Msg.cls_eq_iff.mpr e5
  have c6 : app "atttrus" [Q t] = app "atttrus" [Q a] := by simpa [Q_app] using Msg.cls_eq_iff.mpr e6
  have c7 : app "attwwt" [Q t] = app "attwwt" [Q a] := by simpa [Q_app] using Msg.cls_eq_iff.mpr e7
  have c8 : app "attwt" [Q t] = app "attwt" [Q a] := by simpa [Q_app] using Msg.cls_eq_iff.mpr e8
  have c9 : app "attut" [Q t] = app "attut" [Q a] := by simpa [Q_app] using Msg.cls_eq_iff.mpr e9
  exact ⟨c0 ▸ h0, c1 ▸ h1, c2 ▸ h2, c3 ▸ h3, c4 ▸ h4, c5 ▸ h5, c6 ▸ h6, c7 ▸ h7, c8 ▸ h8, c9 ▸ h9⟩

/-! ## Execution invariant -/

def FreshKeyInv (ex : Exe) (k atts : C) : Prop :=
  ∃ f : FV, k = Q (.fresh f) ∧
    (IsTrAtts atts → trKey ex f) ∧
    (IsUsAtts atts → usKey ex f) ∧
    (IsUntAtts atts → ¬ trKey ex f ∧ ¬ usKey ex f)

def CreateObjInv (ex : Exe) (k atts : C) : Prop :=
  (IsTrAtts atts ∧ IsTrNF ex (nf k)) ∨
  (IsUsAtts atts ∧ IsUsNF ex (nf k)) ∨
  (IsUntAtts atts ∧ Safe ex k)

def ObjInv (ex : Exe) (k : NF) (atts : C) : Prop :=
  (IsTrAtts atts ∧ IsTrNF ex k) ∨
  (IsUsAtts atts ∧ (safeNF (trKey ex) (usKey ex) k ∨ IsUsNF ex k)) ∨
  (IsUntAtts atts ∧ safeNF (trKey ex) (usKey ex) k)

def InsertInv (ex : Exe) (key val : C) : Prop :=
  (nf key = .app "pair" [.pub "template".toUTF8, .pub "trusted".toUTF8] ∧ IsTrAtts val) ∨
  (nf key = .app "pair" [.pub "template".toUTF8, .pub "usage".toUTF8] ∧ IsUsAtts val) ∨
  (nf key = .app "pair" [.pub "template".toUTF8, .pub "untrusted".toUTF8] ∧ IsUntAtts val) ∨
  (∃ h, nf key = .app "pair" [.pub "obj".toUTF8, h] ∧ ObjInv ex (nf (ckey val)) (ctem val))

def isConstrainedName : String → Bool
  | "Fr" | "K" | "Out" | "In" | "Insert" | "NewKey"
  | "State_0111111111111" | "State_01111111111111" | "State_011111111111111"
  | "State_0111111111111111" | "State_01111111111111111"
  | "State_011111111111111111" | "State_0111111111111111111" | "State_01111111111111111111"
  | "State_011111111111111111111" | "State_0111111111111111111111"
  | "State_01111111121" | "State_011111111211" | "State_0111111112111"
  | "State_01111111121111" | "State_011111111211111" | "State_0111111112111111"
  | "State_0111111121" | "State_01111111211" | "State_011111112111"
  | "State_0111111121111" | "State_01111111211111"
  | "State_01111112111" | "State_011111121111" | "State_0111111211111"
  | "State_01111112111111" | "State_011111121111111" | "State_0111111211111111"
  | "State_01111121" | "State_011111211" | "State_0111112111"
  | "State_01111121111" | "State_011111211111" | "State_0111112111111"
  | "State_01111121111111" | "State_011111211111111"
  | "State_0111112111111111" | "State_01111121111111111" | "State_011111211111111111"
  | "State_0111112111111111111" | "State_01111121111111111111" | "State_011111211111111111111"
  | "State_011112111" | "State_0111121111" | "State_01111211111" => true
  | _ => false

abbrev Holds (ex : Exe) (f : GFact FV PV E) : Prop :=
  match f.name with
  | "Fr" => ∃ n : FV, field 0 f = Q (.fresh n)
  | "K" | "Out" | "In" => Safe ex (field 0 f)
  | "Insert" => InsertInv ex (field 0 f) (field 1 f)
  | "NewKey" => nf (field 2 f) = .pub "on".toUTF8 → ¬ Safe ex (field 1 f)
  | "State_0111111111111" => Safe ex (field 2 f)
  | "State_01111111111111" => Safe ex (field 2 f) ∧ FreshKeyInv ex (field 3 f) (field 1 f)
  | "State_011111111111111" => Safe ex (field 2 f) ∧ FreshKeyInv ex (field 3 f) (field 1 f) ∧ AnyAtts (field 5 f)
  | "State_0111111111111111" | "State_01111111111111111" => Safe ex (field 2 f) ∧ CreateObjInv ex (field 3 f) (field 1 f)
  | "State_011111111111111111" | "State_0111111111111111111" | "State_01111111111111111111"
  | "State_011111111111111111111" | "State_0111111111111111111111" => Safe ex (field 2 f)
  | "State_01111111121" => Safe ex (csenc (field 2 f) (field 1 f))
  | "State_011111111211" => Safe ex (csenc (field 3 f) (field 2 f))
  | "State_0111111112111" => Safe ex (csenc (field 3 f) (field 2 f)) ∧ ObjInv ex (nf (ckey (field 4 f))) (ctem (field 4 f))
  | "State_01111111121111" => Safe ex (csenc (field 3 f) (field 2 f)) ∧ ¬ IsTrNF ex (nf (ckey (field 4 f)))
  | "State_011111111211111" | "State_0111111112111111" => Safe ex (field 3 f)
  | "State_0111111121" => Safe ex (field 1 f)
  | "State_01111111211" => Safe ex (field 2 f)
  | "State_011111112111" => Safe ex (field 2 f) ∧ ObjInv ex (nf (ckey (field 3 f))) (ctem (field 3 f))
  | "State_0111111121111" | "State_01111111211111" => Safe ex (csenc (field 2 f) (ckey (field 3 f)))
  | "State_01111112111" => ObjInv ex (nf (ckey (field 3 f))) (ctem (field 3 f))
  | "State_011111121111" => ObjInv ex (nf (ckey (field 3 f))) (ctem (field 3 f)) ∧ ObjInv ex (nf (ckey (field 4 f))) (ctem (field 4 f))
  | "State_0111111211111" => IsTrAtts (ctem (field 3 f)) ∧ IsTrNF ex (nf (ckey (field 3 f))) ∧ ObjInv ex (nf (ckey (field 4 f))) (ctem (field 4 f))
  | "State_01111112111111" => IsTrNF ex (nf (ckey (field 3 f))) ∧ ObjInv ex (nf (ckey (field 4 f))) (ctem (field 4 f)) ∧ IsUsAtts (field 5 f)
  | "State_011111121111111" | "State_0111111211111111" => Safe ex (csenc (ckey (field 4 f)) (ckey (field 3 f)))
  | "State_01111121" => Safe ex (csenc (field 3 f) (field 2 f))
  | "State_011111211" => Safe ex (csenc (field 4 f) (field 3 f))
  | "State_0111112111" => Safe ex (csenc (field 4 f) (field 3 f)) ∧ ObjInv ex (nf (ckey (field 5 f))) (ctem (field 5 f))
  | "State_01111121111" => Safe ex (csenc (field 4 f) (field 3 f)) ∧ IsTrAtts (ctem (field 5 f)) ∧ IsTrNF ex (nf (ckey (field 5 f)))
  | "State_011111211111" => (Safe ex (field 4 f) ∨ IsUsNF ex (nf (field 4 f))) ∧ IsTrAtts (ctem (field 5 f))
  | "State_0111112111111" => (Safe ex (field 4 f) ∨ IsUsNF ex (nf (field 4 f))) ∧ IsUsAtts (field 5 f)
  | "State_01111121111111" => ObjInv ex (nf (field 4 f)) (field 1 f)
  | "State_011111211111111" => Safe ex (field 3 f) ∧ ObjInv ex (nf (field 5 f)) (field 1 f)
  | "State_0111112111111111" | "State_01111121111111111" | "State_011111211111111111"
  | "State_0111112111111111111" | "State_01111121111111111111" | "State_011111211111111111111" => Safe ex (field 3 f)
  | "State_011112111" => ObjInv ex (nf (ckey (field 2 f))) (ctem (field 2 f))
  | "State_0111121111" | "State_01111211111" => Safe ex (ckey (field 2 f))
  | _ => True

theorem holds_unconstrained (ex : Exe) (f : GFact FV PV E) (h : isConstrainedName f.name = false) :
    Holds ex f := by
  unfold isConstrainedName at h
  unfold Holds
  split <;> simp_all

def ruleUnconstrained (r : Rule) : Bool :=
  (r.conclusions ++ r.actions).all (fun q => !isConstrainedName q.name)

theorem holds_of_ruleUnconstrained {ex : Exe} {r : Rule} {σ : GS}
    (hu : ruleUnconstrained r = true) :
    ∀ q ∈ r.conclusions ++ r.actions, Holds ex (q.inst E σ) := by
  intro q hq
  apply holds_unconstrained
  have h := List.all_eq_true.mp hu q hq
  simpa [Fact.inst] using h

def handledList : List Nat :=
  [1,2,3,12,13,14,16,18,19,20,21,22,23,24,27,28,29,31,33,35,36,40,41,42,44,46,47,
   52,54,56,58,60,62,63,67,68,69,71,73,75,77,79,80,81,82,83,84,85,86,93,95,97,98]

theorem other_rules_unconstrained :
    (List.range 101).all (fun k =>
      decide (k ∈ handledList) ||
      match deep.rules[k]? with | some rr => ruleUnconstrained rr | none => true) = true := by
  decide +kernel

theorem strong_step_invariant {ex : Exe} (valid : Valid ex)
    (property : GFact FV PV E → Prop)
    (step : ∀ {i r σ}, Fire ex i r σ → r ∈ Rules ++ [freshRule] →
      (∀ j, (hj : j < ex.seq.length) → j < i → ∀ p ∈ (ex.seq[j]'hj).1.actions, property p) →
      (∀ p ∈ r.premises, property (p.inst E σ)) →
      ∀ p ∈ r.conclusions ++ r.actions, property (p.inst E σ))
    (i : Nat) (hi : i < ex.seq.length) :
    ∀ p ∈ (ex.seq[i]'hi).1.conclusions ++ (ex.seq[i]'hi).1.actions, property p := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    obtain ⟨r, hr, σ, sorted, eq⟩ := followsSteps_instance valid.2.1 hi
    have pre (p : Fact TheoryTerm) (hp : p ∈ r.premises) : property (p.inst E σ) := by
      have prem : p.inst E σ ∈ (ex.seq[i]'hi).1.premises := eq ▸ List.mem_map_of_mem hp
      rcases Execution.earlier_conclusion valid.2.1 _ hi prem with empty | ⟨j, hj, mem⟩
      · rw [valid.1] at empty
        exact (Multiset.not_toSet_empty _ empty).elim
      · exact ih j hj (by omega) _ (List.mem_append_left _ mem)
    have earlier (j : Nat) (hj : j < ex.seq.length) (hlt : j < i) (p : GFact FV PV E)
        (hp : p ∈ (ex.seq[j]'hj).1.actions) : property p :=
      ih j hlt hj p (List.mem_append_right _ hp)
    intro p hp
    rw [eq] at hp
    change p ∈ r.conclusions.map (Fact.inst E σ) ++ r.actions.map (Fact.inst E σ) at hp
    rw [← List.map_append] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact step ⟨sorted, hi, eq⟩ hr earlier pre q hq

theorem strong_action_invariant {ex : Exe} (valid : Valid ex)
    (property : GFact FV PV E → Prop)
    (step : ∀ {i r σ}, Fire ex i r σ → r ∈ Rules ++ [freshRule] →
      (∀ j, (hj : j < ex.seq.length) → j < i → ∀ p ∈ (ex.seq[j]'hj).1.actions, property p) →
      (∀ p ∈ r.premises, property (p.inst E σ)) →
      ∀ p ∈ r.conclusions ++ r.actions, property (p.inst E σ))
    {f t} (seen : ex.trace.actionOccursAt f t) : property f := by
  obtain ⟨k, _, ⟨positive, bound⟩, event⟩ := seen
  have len : k ≤ ex.seq.length := by simpa [Execution.trace, traceOf_length] using bound
  exact strong_step_invariant valid property step (k - 1) (by omega) f
    (List.mem_append_right _ ((traceOf_at ex.seq positive len f).mp event))

theorem insert_obj_of_inv {ex : Exe} {h v : C} (hinv : InsertInv ex (cpair (lit "obj") h) v) :
    ObjInv ex (nf (ckey v)) (ctem v) := by
  unfold InsertInv at hinv
  rw [nf_pair, nf_lit] at hinv
  rcases hinv with ⟨eq, _⟩ | ⟨eq, _⟩ | ⟨eq, _⟩ | ⟨_, _, hobj⟩
  · exact (pub_ne (by decide) (List.cons.inj (NF.app.inj eq).2).1).elim
  · exact (pub_ne (by decide) (List.cons.inj (NF.app.inj eq).2).1).elim
  · exact (pub_ne (by decide) (List.cons.inj (NF.app.inj eq).2).1).elim
  · exact hobj

theorem insert_tmpl_of_inv {ex : Exe} {ptr t : C} (hinv : InsertInv ex (cpair (lit "template") ptr) t) :
    AnyAtts t := by
  unfold InsertInv at hinv
  rw [nf_pair, nf_lit] at hinv
  rcases hinv with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, eq, _⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)
  · exact (pub_ne (by decide) (List.cons.inj (NF.app.inj eq).2).1).elim

theorem insert_usage_of_inv {ex : Exe} {ptr t : C}
    (hp : nf ptr = .pub "usage".toUTF8)
    (hinv : InsertInv ex (cpair (lit "template") ptr) t) :
    IsUsAtts t := by
  unfold InsertInv at hinv
  rw [nf_pair, nf_lit, hp] at hinv
  rcases hinv with ⟨eq, _⟩ | ⟨_, h⟩ | ⟨eq, _⟩ | ⟨_, eq, _⟩
  · exact (pub_ne (by decide) (List.cons.inj (List.cons.inj (NF.app.inj eq).2).2).1).elim
  · exact h
  · exact (pub_ne (by decide) (List.cons.inj (List.cons.inj (NF.app.inj eq).2).2).1).elim
  · exact (pub_ne (by decide) (List.cons.inj (NF.app.inj eq).2).1).elim

theorem holds_insert_pair {ex : Exe} {tag : String} {x y : M}
    (h : Holds ex (row "Insert" [Q (.app (sym "pair") [.pub (PubConst.const tag), x]), Q y])) :
    InsertInv ex (cpair (lit tag) (Q x)) (Q y) := by
  change InsertInv ex (Q (.app (sym "pair") [.pub (PubConst.const tag), x])) (Q y) at h
  simpa only [Q_app, List.map_cons, List.map_nil] using h

theorem hasAtts_tem_pair {k a : C} {w u e d s ex' tr wwt wt ut : String}
    (h : HasAtts a w u e d s ex' tr wwt wt ut) :
    HasAtts (ctem (cpair k a)) w u e d s ex' tr wwt wt ut := by
  have step (fn : String) (v : String) (hs : nf (app fn [a]) = .pub v.toUTF8) :
      nf (app fn [ctem (cpair k a)]) = .pub v.toUTF8 := by
    rw [nf_app, List.map_cons, List.map_nil, nf_tem_pair]
    simpa only [nf_app, List.map_cons, List.map_nil] using hs
  exact ⟨step _ _ h.1, step _ _ h.2.1, step _ _ h.2.2.1, step _ _ h.2.2.2.1,
    step _ _ h.2.2.2.2.1, step _ _ h.2.2.2.2.2.1, step _ _ h.2.2.2.2.2.2.1,
    step _ _ h.2.2.2.2.2.2.2.1, step _ _ h.2.2.2.2.2.2.2.2.1, step _ _ h.2.2.2.2.2.2.2.2.2⟩

theorem step_holds {ex : Exe} (valid : Valid ex) (adm : deep.Admits ex.trace)
    (θ : Valuation FV PV) (sorted : θ.RespectsSorts deep.sig)
    {i : Nat} {r : Rule} {σ : GS} (fire : Fire ex i r σ) (mem : r ∈ Rules ++ [freshRule])
    (earlier : ∀ j, (hj : j < ex.seq.length) → j < i → ∀ p ∈ (ex.seq[j]'hj).1.actions, Holds ex p)
    (pre : ∀ p ∈ r.premises, Holds ex (p.inst E σ)) :
    ∀ q ∈ r.conclusions ++ r.actions, Holds ex (q.inst E σ) := by
  rcases List.mem_append.mp mem with hr | hfr
  · rcases List.mem_append.mp hr with hprot | hded
    · by_cases hu : ruleUnconstrained r = true
      · exact holds_of_ruleUnconstrained hu
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hprot
      by_cases hm : idx ∈ handledList
      · simp only [handledList, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · -- rule 1
          intro q hq
          change q ∈ [dconc 1 0, dact 1 0] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · trivial
          · left
            refine ⟨rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> (rw [nf_app]; rfl)
        · -- rule 2
          intro q hq
          change q ∈ [dconc 2 0, dact 2 0] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · trivial
          · right; left
            refine ⟨rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> (rw [nf_app]; rfl)
        · -- rule 3
          intro q hq
          change q ∈ [dconc 3 0, dact 3 0] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · trivial
          · right; right; left
            refine ⟨rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> (rw [nf_app]; rfl)
        -- Create thread (12..24)
        · -- rule 12
          intro q hq
          change q ∈ [dconc 12 0] at hq
          obtain rfl := List.mem_singleton.mp hq
          obtain ⟨n, hn⟩ : ∃ n : FV, Q (V σ "h") = Q (.fresh n) := pre (dpre 12 1) (.tail _ (.head _))
          have hfr : ⟨"Fr", false, [Q (.fresh n)]⟩ ∈ ((DR 12).inst E σ).premises := by
            rw [← hn]; exact List.mem_map_of_mem (f := Fact.inst E σ) (List.getElem_mem (l := (DR 12).premises) (n := 1) (by decide))
          have hnk := not_key_of_other_fr valid (r := DR 12) fire hfr (by decide)
          change safeNF (trKey ex) (usKey ex) (nf (Q (V σ "h")))
          rw [hn, nf_fresh, safeNF_fresh]; exact hnk
        · -- rule 13
          intro q hq
          change q ∈ [dconc 13 0] at hq
          obtain rfl := List.mem_singleton.mp hq
          have hh : Safe ex (Q (V σ "h")) := pre (dpre 13 0) (.head _)
          obtain ⟨f, hf⟩ : ∃ f : FV, Q (V σ "k") = Q (.fresh f) := pre (dpre 13 1) (.tail _ (.head _))
          refine ⟨hh, f, hf, ?_, ?_, ?_⟩
          · intro htr; exact ⟨i, σ, fire, hf, htr⟩
          · intro hus; exact ⟨i, σ, fire, hf, hus⟩
          · intro hunt
            change IsUntAtts (Q (V σ "atts")) at hunt
            constructor
            · rintro ⟨j, τ, fj, hj, htr⟩
              have eq := fr13_unique valid fire fj hf hj
              rw [eq] at hunt
              exact pub_ne (by decide) (hunt.2.2.2.2.1.symm.trans htr.2.2.2.2.1)
            · rintro ⟨j, τ, fj, hj, hus⟩
              have eq := fr13_unique valid fire fj hf hj
              rw [eq] at hunt
              exact pub_ne (by decide) (hunt.2.2.2.2.1.symm.trans hus.2.2.2.2.1)
        · -- rule 14
          intro q hq
          change q ∈ [dconc 14 0, dact 14 0] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · have ⟨hh, hk⟩ : Safe ex (Q (V σ "h")) ∧ FreshKeyInv ex (Q (V σ "k")) (Q (V σ "atts")) :=
              pre (dpre 14 0) (.head _)
            have hact : row "IsIn" [Q (.app (sym "pair") [.pub (PubConst.const "template"), V σ "ptr"]), Q (V σ "templ")] ∈ (ex.seq[i]'fire.within).1.actions := by
              rw [fire.same]; exact List.mem_map_of_mem (f := Fact.inst E σ) (List.getElem_mem (l := (DR 14).actions) (n := 0) (by decide))
            obtain ⟨j, hj, hlt, hins⟩ := set_in_earlier adm θ sorted fire.within
              (built_pair (built_pub "template") (fire.sorted ⟨"ptr", .msg⟩))
              (fire.sorted ⟨"templ", .msg⟩) hact
            exact ⟨hh, hk, insert_tmpl_of_inv (holds_insert_pair (earlier j hj hlt _ hins))⟩
          · trivial
        · -- rule 16
          intro q hq
          change q ∈ [dconc 16 0, dact 16 0] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · have ⟨hh, ⟨f, hf, htrf, husf, huntf⟩, hany⟩ :
                Safe ex (Q (V σ "h")) ∧ FreshKeyInv ex (Q (V σ "k")) (Q (V σ "atts")) ∧ AnyAtts (Q (V σ "templ")) :=
              pre (dpre 16 0) (.head _)
            have hact : row "Pred_permits"
                [Q (.app (sym "attwrap") [V σ "templ"]), Q (.app (sym "attunwrap") [V σ "templ"]),
                 Q (.app (sym "attenc") [V σ "templ"]), Q (.app (sym "attdec") [V σ "templ"]),
                 Q (.app (sym "attsens") [V σ "templ"]), Q (.app (sym "attextr") [V σ "templ"]),
                 Q (.app (sym "atttrus") [V σ "templ"]), Q (.app (sym "attwwt") [V σ "templ"]),
                 Q (.app (sym "attwt") [V σ "templ"]), Q (.app (sym "attut") [V σ "templ"]),
                 Q (.app (sym "attwrap") [V σ "atts"]), Q (.app (sym "attunwrap") [V σ "atts"]),
                 Q (.app (sym "attenc") [V σ "atts"]), Q (.app (sym "attdec") [V σ "atts"]),
                 Q (.app (sym "attsens") [V σ "atts"]), Q (.app (sym "attextr") [V σ "atts"]),
                 Q (.app (sym "atttrus") [V σ "atts"]), Q (.app (sym "attwwt") [V σ "atts"]),
                 Q (.app (sym "attwt") [V σ "atts"]), Q (.app (sym "attut") [V σ "atts"])] ∈ (ex.seq[i]'fire.within).1.actions := by
              rw [fire.same]; exact List.mem_map_of_mem (f := Fact.inst E σ) (List.getElem_mem (l := (DR 16).actions) (n := 0) (by decide))
            have hperm := pred_permits_of adm θ sorted fire.within (fire.sorted ⟨"templ", .msg⟩) (fire.sorted ⟨"atts", .msg⟩) hact
            refine ⟨hh, ?_⟩
            rcases hany with htr | hus | hunt
            · have ha := hperm _ _ _ _ _ _ _ _ _ _ htr
              exact .inl ⟨ha, by change IsTrNF ex (nf (Q (V σ "k"))); rw [hf, nf_fresh]; exact htrf ha⟩
            · have ha := hperm _ _ _ _ _ _ _ _ _ _ hus
              exact .inr (.inl ⟨ha, by change IsUsNF ex (nf (Q (V σ "k"))); rw [hf, nf_fresh]; exact husf ha⟩)
            · have ha := hperm _ _ _ _ _ _ _ _ _ _ hunt
              exact .inr (.inr ⟨ha, by change safeNF (trKey ex) (usKey ex) (nf (Q (V σ "k"))); rw [hf, nf_fresh, safeNF_fresh]; exact huntf ha⟩)
          · trivial
        · -- rule 18
          intro q hq
          change q ∈ [dconc 18 0, dact 18 0, dact 18 1] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          have hpre : Safe ex (Q (V σ "h")) ∧ CreateObjInv ex (Q (V σ "k")) (Q (V σ "atts")) :=
            pre (dpre 18 0) (.head _)
          rcases hq with rfl | rfl | rfl
          · exact hpre
          · trivial
          · intro hon hs
            change nf (Q (.app (sym "attsens") [V σ "atts"])) = .pub "on".toUTF8 at hon
            rw [Q_app, List.map_cons, List.map_nil] at hon
            change safeNF (trKey ex) (usKey ex) (nf (Q (V σ "k"))) at hs
            rcases hpre.2 with ⟨_, htr⟩ | ⟨_, hus⟩ | ⟨hunt, _⟩
            · exact not_tr_of_safe hs htr
            · cases hnk : nf (Q (V σ "k")) with
              | fresh g => rw [hnk] at hus hs; exact (safeNF_fresh.mp hs).2 hus
              | pub _ => rw [hnk] at hus; exact hus
              | app _ _ => rw [hnk] at hus; exact hus
            · exact pub_ne (by decide) (hon.symm.trans hunt.2.2.2.2.1)
        · -- rule 19
          intro q hq
          change q ∈ [dconc 19 0, dact 19 0] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          have hpre : Safe ex (Q (V σ "h")) ∧ CreateObjInv ex (Q (V σ "k")) (Q (V σ "atts")) :=
            pre (dpre 19 0) (.head _)
          rcases hq with rfl | rfl
          · exact hpre.1
          · right; right; right
            refine ⟨nf (Q (V σ "h")), ?_, ?_⟩
            · change nf (Q (.app (sym "pair") [.pub (PubConst.const "obj"), V σ "h"])) = _
              rw [Q_app, List.map_cons, List.map_cons, List.map_nil, nf_pair, nf_lit]
            · change ObjInv ex (nf (ckey (Q (.app (sym "pair") [V σ "k", V σ "atts"]))))
                (ctem (Q (.app (sym "pair") [V σ "k", V σ "atts"])))
              simp only [Q_app, List.map_cons, List.map_nil]
              rw [nf_key_pair]
              rcases hpre.2 with ⟨ha, htr⟩ | ⟨ha, hus⟩ | ⟨ha, hs⟩
              · exact .inl ⟨hasAtts_tem_pair ha, htr⟩
              · exact .inr (.inl ⟨hasAtts_tem_pair ha, .inr hus⟩)
              · exact .inr (.inr ⟨hasAtts_tem_pair ha, hs⟩)
        · -- rule 20
          intro q hq; change q ∈ [dconc 20 0, dact 20 0, dact 20 1] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl <;> first | exact pre (dpre 20 0) (.head _) | trivial
        · -- rule 21
          intro q hq; change q ∈ [dconc 21 0, dact 21 0, dact 21 1] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl <;> first | exact pre (dpre 21 0) (.head _) | trivial
        · -- rule 22
          intro q hq; change q ∈ [dconc 22 0, dact 22 0, dact 22 1] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl <;> first | exact pre (dpre 22 0) (.head _) | trivial
        · -- rule 23
          intro q hq; change q ∈ [dconc 23 0, dact 23 0, dact 23 1] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl <;> first | exact pre (dpre 23 0) (.head _) | trivial
        · -- rule 24
          intro q hq; change q ∈ [dconc 24 0, dconc 24 1] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl <;> first | exact pre (dpre 24 0) (.head _) | trivial
        -- Decrypt thread (27..36)
        · -- rule 27
          intro q hq; change q ∈ [dconc 27 0] at hq; obtain rfl := List.mem_singleton.mp hq
          have hin : Safe ex (Q (.app (sym "pair") [V σ "h", .app (sym "senc") [V σ "m", V σ "k"]])) :=
            pre (dpre 27 1) (.tail _ (.head _))
          simp only [Q_app, List.map_cons, List.map_nil] at hin
          change safeNF (trKey ex) (usKey ex) (nf (cpair (Q (V σ "h")) (csenc (Q (V σ "m")) (Q (V σ "k"))))) at hin
          rw [nf_pair, safeNF_pair] at hin
          exact hin.2
        · -- rule 28
          intro q hq; change q ∈ [dconc 28 0, dact 28 0] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl <;> first | exact pre (dpre 28 0) (.head _) | trivial
        · -- rule 29
          intro q hq; change q ∈ [dconc 29 0, dact 29 0] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · have hs := pre (dpre 29 0) (.head _)
            have hact : row "IsIn" [Q (.app (sym "pair") [.pub (PubConst.const "obj"), V σ "h"]), Q (V σ "v")] ∈ (ex.seq[i]'fire.within).1.actions := by
              rw [fire.same]; exact List.mem_map_of_mem (f := Fact.inst E σ) (List.getElem_mem (l := (DR 29).actions) (n := 0) (by decide))
            obtain ⟨j, hj, hlt, hins⟩ := set_in_earlier adm θ sorted fire.within
              (built_pair (built_pub "obj") (fire.sorted ⟨"h", .msg⟩))
              (fire.sorted ⟨"v", .msg⟩) hact
            exact ⟨hs, insert_obj_of_inv (holds_insert_pair (earlier j hj hlt _ hins))⟩
          · trivial
        · -- rule 31
          intro q hq; change q ∈ [dconc 31 0, dact 31 0] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · have ⟨hs, hobj⟩ :
                Safe ex (csenc (Q (V σ "m")) (Q (V σ "k"))) ∧ ObjInv ex (nf (ckey (Q (V σ "v")))) (ctem (Q (V σ "v"))) :=
              pre (dpre 31 0) (.head _)
            let tv : M := .app (sym "tem") [V σ "v"]
            have htv : Msg.Built deep.sig tv := built_app1 "tem" (by decide) (fire.sorted ⟨"v", .msg⟩)
            have hact : row "Pred_can_decrypt"
                [Q (.app (sym "attwrap") [tv]), Q (.app (sym "attunwrap") [tv]), Q (.app (sym "attenc") [tv]),
                 Q (.app (sym "attdec") [tv]), Q (.app (sym "attsens") [tv]), Q (.app (sym "attextr") [tv]),
                 Q (.app (sym "atttrus") [tv]), Q (.app (sym "attwwt") [tv]), Q (.app (sym "attwt") [tv]),
                 Q (.app (sym "attut") [tv])] ∈ (ex.seq[i]'fire.within).1.actions := by
              rw [fire.same]; exact List.mem_map_of_mem (f := Fact.inst E σ) (List.getElem_mem (l := (DR 31).actions) (n := 0) (by decide))
            have hdec := pred_can_decrypt_of adm θ sorted fire.within
              (built_app1 "attwrap" (by decide) htv) (built_app1 "attunwrap" (by decide) htv)
              (built_app1 "attenc" (by decide) htv) (built_app1 "attdec" (by decide) htv)
              (built_app1 "attsens" (by decide) htv) (built_app1 "attextr" (by decide) htv)
              (built_app1 "atttrus" (by decide) htv) (built_app1 "attwwt" (by decide) htv)
              (built_app1 "attwt" (by decide) htv) (built_app1 "attut" (by decide) htv) hact
            have hdec' : nf (app "attdec" [ctem (Q (V σ "v"))]) = .pub "on".toUTF8 := by
              have := congrArg nf hdec
              simpa only [tv, Q_app, List.map_cons, List.map_nil, nf_lit] using this
            refine ⟨hs, ?_⟩
            rcases hobj with ⟨htr, _⟩ | ⟨_, hks | hku⟩ | ⟨_, hks⟩
            · exact (pub_ne (by decide) (hdec'.symm.trans htr.2.2.2.1)).elim
            · exact not_tr_of_safe hks
            · exact not_tr_of_us valid hku
            · exact not_tr_of_safe hks
          · trivial
        · -- rule 33
          intro q hq; change q ∈ [dconc 33 0, dact 33 0] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · have ⟨hs, hnt⟩ :
                Safe ex (csenc (Q (V σ "m")) (Q (V σ "k"))) ∧ ¬ IsTrNF ex (nf (ckey (Q (V σ "v")))) :=
              pre (dpre 33 0) (.head _)
            have hact : row "Pred_eq" [Q (.app (sym "key") [V σ "v"]), Q (V σ "k")] ∈ (ex.seq[i]'fire.within).1.actions := by
              rw [fire.same]; exact List.mem_map_of_mem (f := Fact.inst E σ) (List.getElem_mem (l := (DR 33).actions) (n := 0) (by decide))
            have heq := pred_eq_of adm θ sorted fire.within
              (built_app1 "key" (by decide) (fire.sorted ⟨"v", .msg⟩)) (fire.sorted ⟨"k", .msg⟩) hact
            have heq' : nf (ckey (Q (V σ "v"))) = nf (Q (V σ "k")) := by
              simpa only [Q_app, List.map_cons, List.map_nil] using congrArg nf heq
            rw [heq'] at hnt
            change safeNF (trKey ex) (usKey ex) (nf (csenc (Q (V σ "m")) (Q (V σ "k")))) at hs
            rw [nf_senc] at hs
            exact safeNF_of_senc_not_tr hs hnt
          · trivial
        · -- rule 35
          intro q hq; change q ∈ [dconc 35 0, dact 35 0, dact 35 1] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl <;> first | exact pre (dpre 35 0) (.head _) | trivial
        · -- rule 36
          intro q hq; change q ∈ [dconc 36 0, dconc 36 1] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl <;> first | exact pre (dpre 36 0) (.head _) | trivial
        -- Encrypt thread (40..47)
        · -- rule 40
          intro q hq; change q ∈ [dconc 40 0] at hq; obtain rfl := List.mem_singleton.mp hq
          have hin : Safe ex (Q (.app (sym "pair") [V σ "h", V σ "m"])) :=
            pre (dpre 40 1) (.tail _ (.head _))
          simp only [Q_app, List.map_cons, List.map_nil] at hin
          change safeNF (trKey ex) (usKey ex) (nf (cpair (Q (V σ "h")) (Q (V σ "m")))) at hin
          rw [nf_pair, safeNF_pair] at hin
          exact hin.2
        · -- rule 41
          intro q hq; change q ∈ [dconc 41 0, dact 41 0] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl <;> first | exact pre (dpre 41 0) (.head _) | trivial
        · -- rule 42
          intro q hq; change q ∈ [dconc 42 0, dact 42 0] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · have hm := pre (dpre 42 0) (.head _)
            have hact : row "IsIn" [Q (.app (sym "pair") [.pub (PubConst.const "obj"), V σ "h"]), Q (V σ "v")] ∈ (ex.seq[i]'fire.within).1.actions := by
              rw [fire.same]; exact List.mem_map_of_mem (f := Fact.inst E σ) (List.getElem_mem (l := (DR 42).actions) (n := 0) (by decide))
            obtain ⟨j, hj, hlt, hins⟩ := set_in_earlier adm θ sorted fire.within
              (built_pair (built_pub "obj") (fire.sorted ⟨"h", .msg⟩))
              (fire.sorted ⟨"v", .msg⟩) hact
            exact ⟨hm, insert_obj_of_inv (holds_insert_pair (earlier j hj hlt _ hins))⟩
          · trivial
        · -- rule 44
          intro q hq; change q ∈ [dconc 44 0, dact 44 0] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · have ⟨hm, hobj⟩ :
                Safe ex (Q (V σ "m")) ∧ ObjInv ex (nf (ckey (Q (V σ "v")))) (ctem (Q (V σ "v"))) :=
              pre (dpre 44 0) (.head _)
            let tv : M := .app (sym "tem") [V σ "v"]
            have htv : Msg.Built deep.sig tv := built_app1 "tem" (by decide) (fire.sorted ⟨"v", .msg⟩)
            have hact : row "Pred_can_encrypt"
                [Q (.app (sym "attwrap") [tv]), Q (.app (sym "attunwrap") [tv]), Q (.app (sym "attenc") [tv]),
                 Q (.app (sym "attdec") [tv]), Q (.app (sym "attsens") [tv]), Q (.app (sym "attextr") [tv]),
                 Q (.app (sym "atttrus") [tv]), Q (.app (sym "attwwt") [tv]), Q (.app (sym "attwt") [tv]),
                 Q (.app (sym "attut") [tv])] ∈ (ex.seq[i]'fire.within).1.actions := by
              rw [fire.same]; exact List.mem_map_of_mem (f := Fact.inst E σ) (List.getElem_mem (l := (DR 44).actions) (n := 0) (by decide))
            have henc := pred_can_encrypt_of adm θ sorted fire.within
              (built_app1 "attwrap" (by decide) htv) (built_app1 "attunwrap" (by decide) htv)
              (built_app1 "attenc" (by decide) htv) (built_app1 "attdec" (by decide) htv)
              (built_app1 "attsens" (by decide) htv) (built_app1 "attextr" (by decide) htv)
              (built_app1 "atttrus" (by decide) htv) (built_app1 "attwwt" (by decide) htv)
              (built_app1 "attwt" (by decide) htv) (built_app1 "attut" (by decide) htv) hact
            have henc' : nf (app "attenc" [ctem (Q (V σ "v"))]) = .pub "on".toUTF8 := by
              simpa only [tv, Q_app, List.map_cons, List.map_nil, nf_lit] using congrArg nf henc
            change safeNF (trKey ex) (usKey ex) (nf (csenc (Q (V σ "m")) (ckey (Q (V σ "v")))))
            rw [nf_senc]
            rcases hobj with ⟨htr, _⟩ | ⟨_, hks | hku⟩ | ⟨_, hks⟩
            · exact (pub_ne (by decide) (henc'.symm.trans htr.2.2.1)).elim
            · exact safeNF_senc_mk hm hks
            · exact safeNF_senc_us hku hm
            · exact safeNF_senc_mk hm hks
          · trivial
        · -- rule 46
          intro q hq; change q ∈ [dconc 46 0, dact 46 0, dact 46 1] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl <;> first | exact pre (dpre 46 0) (.head _) | trivial
        · -- rule 47
          intro q hq; change q ∈ [dconc 47 0, dconc 47 1] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · have hpre : Safe ex (csenc (Q (V σ "m")) (ckey (Q (V σ "v")))) := pre (dpre 47 0) (.head _)
            change Safe ex (Q (.app (sym "senc") [V σ "m", .app (sym "key") [V σ "v"]]))
            simpa only [Q_app, List.map_cons, List.map_nil] using hpre
          · trivial
        -- Wrap thread (52..63)
        · -- rule 52
          intro q hq; change q ∈ [dconc 52 0, dact 52 0] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · have hact : row "IsIn" [Q (.app (sym "pair") [.pub (PubConst.const "obj"), V σ "h1"]), Q (V σ "v1")] ∈ (ex.seq[i]'fire.within).1.actions := by
              rw [fire.same]; exact List.mem_map_of_mem (f := Fact.inst E σ) (List.getElem_mem (l := (DR 52).actions) (n := 0) (by decide))
            obtain ⟨j, hj, hlt, hins⟩ := set_in_earlier adm θ sorted fire.within
              (built_pair (built_pub "obj") (fire.sorted ⟨"h1", .msg⟩))
              (fire.sorted ⟨"v1", .msg⟩) hact
            exact insert_obj_of_inv (holds_insert_pair (earlier j hj hlt _ hins))
          · trivial
        · -- rule 54
          intro q hq; change q ∈ [dconc 54 0, dact 54 0] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · have hv1 := pre (dpre 54 0) (.head _)
            have hact : row "IsIn" [Q (.app (sym "pair") [.pub (PubConst.const "obj"), V σ "h2"]), Q (V σ "v2")] ∈ (ex.seq[i]'fire.within).1.actions := by
              rw [fire.same]; exact List.mem_map_of_mem (f := Fact.inst E σ) (List.getElem_mem (l := (DR 54).actions) (n := 0) (by decide))
            obtain ⟨j, hj, hlt, hins⟩ := set_in_earlier adm θ sorted fire.within
              (built_pair (built_pub "obj") (fire.sorted ⟨"h2", .msg⟩))
              (fire.sorted ⟨"v2", .msg⟩) hact
            exact ⟨hv1, insert_obj_of_inv (holds_insert_pair (earlier j hj hlt _ hins))⟩
          · trivial
        · -- rule 56
          intro q hq; change q ∈ [dconc 56 0, dact 56 0] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · have ⟨hv1, hv2⟩ :
                ObjInv ex (nf (ckey (Q (V σ "v1")))) (ctem (Q (V σ "v1"))) ∧
                ObjInv ex (nf (ckey (Q (V σ "v2")))) (ctem (Q (V σ "v2"))) :=
              pre (dpre 56 0) (.head _)
            let tv1 : M := .app (sym "tem") [V σ "v1"]
            let tv2 : M := .app (sym "tem") [V σ "v2"]
            have htv1 : Msg.Built deep.sig tv1 := built_app1 "tem" (by decide) (fire.sorted ⟨"v1", .msg⟩)
            have htv2 : Msg.Built deep.sig tv2 := built_app1 "tem" (by decide) (fire.sorted ⟨"v2", .msg⟩)
            have hact : row "Pred_can_wrap"
                [Q (.app (sym "attwrap") [tv1]), Q (.app (sym "attunwrap") [tv1]), Q (.app (sym "attenc") [tv1]),
                 Q (.app (sym "attdec") [tv1]), Q (.app (sym "attsens") [tv1]), Q (.app (sym "attextr") [tv1]),
                 Q (.app (sym "atttrus") [tv1]), Q (.app (sym "attwwt") [tv1]), Q (.app (sym "attwt") [tv1]),
                 Q (.app (sym "attut") [tv1]),
                 Q (.app (sym "attwrap") [tv2]), Q (.app (sym "attunwrap") [tv2]), Q (.app (sym "attenc") [tv2]),
                 Q (.app (sym "attdec") [tv2]), Q (.app (sym "attsens") [tv2]), Q (.app (sym "attextr") [tv2]),
                 Q (.app (sym "atttrus") [tv2]), Q (.app (sym "attwwt") [tv2]), Q (.app (sym "attwt") [tv2]),
                 Q (.app (sym "attut") [tv2])] ∈ (ex.seq[i]'fire.within).1.actions := by
              rw [fire.same]; exact List.mem_map_of_mem (f := Fact.inst E σ) (List.getElem_mem (l := (DR 56).actions) (n := 0) (by decide))
            have hwrap := pred_can_wrap_of adm θ sorted fire.within
              (built_app1 "attwrap" (by decide) htv1) (built_app1 "attunwrap" (by decide) htv1)
              (built_app1 "attenc" (by decide) htv1) (built_app1 "attdec" (by decide) htv1)
              (built_app1 "attsens" (by decide) htv1) (built_app1 "attextr" (by decide) htv1)
              (built_app1 "atttrus" (by decide) htv1) (built_app1 "attwwt" (by decide) htv1)
              (built_app1 "attwt" (by decide) htv1) (built_app1 "attut" (by decide) htv1)
              (built_app1 "attwrap" (by decide) htv2) (built_app1 "attunwrap" (by decide) htv2)
              (built_app1 "attenc" (by decide) htv2) (built_app1 "attdec" (by decide) htv2)
              (built_app1 "attsens" (by decide) htv2) (built_app1 "attextr" (by decide) htv2)
              (built_app1 "atttrus" (by decide) htv2) (built_app1 "attwwt" (by decide) htv2)
              (built_app1 "attwt" (by decide) htv2) (built_app1 "attut" (by decide) htv2) hact
            have hwrap' : nf (app "attwrap" [ctem (Q (V σ "v1"))]) = .pub "on".toUTF8 := by
              simpa only [tv1, Q_app, List.map_cons, List.map_nil, nf_lit] using congrArg nf hwrap
            rcases hv1 with ⟨ha1, htr1⟩ | ⟨ha1, _⟩ | ⟨ha1, _⟩
            · exact ⟨ha1, htr1, hv2⟩
            · exact (pub_ne (by decide) (hwrap'.symm.trans ha1.1)).elim
            · exact (pub_ne (by decide) (hwrap'.symm.trans ha1.1)).elim
          · trivial
        · -- rule 58
          intro q hq; change q ∈ [dconc 58 0, dact 58 0] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · have ⟨ha1, htr1, hv2⟩ :
                IsTrAtts (ctem (Q (V σ "v1"))) ∧ IsTrNF ex (nf (ckey (Q (V σ "v1")))) ∧
                ObjInv ex (nf (ckey (Q (V σ "v2")))) (ctem (Q (V σ "v2"))) :=
              pre (dpre 58 0) (.head _)
            let ptr : M := .app (sym "attwt") [.app (sym "tem") [V σ "v1"]]
            have hptr : Msg.Built deep.sig ptr :=
              built_app1 "attwt" (by decide) (built_app1 "tem" (by decide) (fire.sorted ⟨"v1", .msg⟩))
            have hact : row "IsIn" [Q (.app (sym "pair") [.pub (PubConst.const "template"), ptr]), Q (V σ "wt")] ∈ (ex.seq[i]'fire.within).1.actions := by
              rw [fire.same]; exact List.mem_map_of_mem (f := Fact.inst E σ) (List.getElem_mem (l := (DR 58).actions) (n := 0) (by decide))
            obtain ⟨j, hj, hlt, hins⟩ := set_in_earlier adm θ sorted fire.within
              (built_pair (built_pub "template") hptr) (fire.sorted ⟨"wt", .msg⟩) hact
            have hinv := holds_insert_pair (earlier j hj hlt _ hins)
            simp only [ptr, Q_app, List.map_cons, List.map_nil] at hinv
            exact ⟨htr1, hv2, insert_usage_of_inv ha1.2.2.2.2.2.2.2.2.1 hinv⟩
          · trivial
        · -- rule 60
          intro q hq; change q ∈ [dconc 60 0, dact 60 0] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · have ⟨htr1, hv2, hwt⟩ :
                IsTrNF ex (nf (ckey (Q (V σ "v1")))) ∧
                ObjInv ex (nf (ckey (Q (V σ "v2")))) (ctem (Q (V σ "v2"))) ∧
                IsUsAtts (Q (V σ "wt")) :=
              pre (dpre 60 0) (.head _)
            let tv2 : M := .app (sym "tem") [V σ "v2"]
            have htv2 : Msg.Built deep.sig tv2 := built_app1 "tem" (by decide) (fire.sorted ⟨"v2", .msg⟩)
            have hact : row "Pred_permits"
                [Q (.app (sym "attwrap") [V σ "wt"]), Q (.app (sym "attunwrap") [V σ "wt"]),
                 Q (.app (sym "attenc") [V σ "wt"]), Q (.app (sym "attdec") [V σ "wt"]),
                 Q (.app (sym "attsens") [V σ "wt"]), Q (.app (sym "attextr") [V σ "wt"]),
                 Q (.app (sym "atttrus") [V σ "wt"]), Q (.app (sym "attwwt") [V σ "wt"]),
                 Q (.app (sym "attwt") [V σ "wt"]), Q (.app (sym "attut") [V σ "wt"]),
                 Q (.app (sym "attwrap") [tv2]), Q (.app (sym "attunwrap") [tv2]),
                 Q (.app (sym "attenc") [tv2]), Q (.app (sym "attdec") [tv2]),
                 Q (.app (sym "attsens") [tv2]), Q (.app (sym "attextr") [tv2]),
                 Q (.app (sym "atttrus") [tv2]), Q (.app (sym "attwwt") [tv2]),
                 Q (.app (sym "attwt") [tv2]), Q (.app (sym "attut") [tv2])] ∈ (ex.seq[i]'fire.within).1.actions := by
              rw [fire.same]; exact List.mem_map_of_mem (f := Fact.inst E σ) (List.getElem_mem (l := (DR 60).actions) (n := 0) (by decide))
            have ha2 : IsUsAtts (ctem (Q (V σ "v2"))) := by
              have := pred_permits_of adm θ sorted fire.within (fire.sorted ⟨"wt", .msg⟩) htv2 hact _ _ _ _ _ _ _ _ _ _ hwt
              simpa only [tv2, Q_app, List.map_cons, List.map_nil] using this
            change safeNF (trKey ex) (usKey ex) (nf (csenc (ckey (Q (V σ "v2"))) (ckey (Q (V σ "v1")))))
            rw [nf_senc]
            rcases hv2 with ⟨hb, _⟩ | ⟨_, hs | hu⟩ | ⟨hb, _⟩
            · exact (pub_ne (by decide) (ha2.1.symm.trans hb.1)).elim
            · exact safeNF_senc_tr htr1 (.inl hs)
            · cases hk2 : nf (ckey (Q (V σ "v2"))) with
              | fresh g => rw [hk2] at hu; exact safeNF_senc_tr htr1 (.inr ⟨g, rfl, hu⟩)
              | pub _ => rw [hk2] at hu; exact hu.elim
              | app _ _ => rw [hk2] at hu; exact hu.elim
            · exact (pub_ne (by decide) (ha2.2.2.2.2.1.symm.trans hb.2.2.2.2.1)).elim
          · trivial
        · -- rule 62
          intro q hq; change q ∈ [dconc 62 0, dact 62 0, dact 62 1] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl <;> first | exact pre (dpre 62 0) (.head _) | trivial
        · -- rule 63
          intro q hq; change q ∈ [dconc 63 0, dconc 63 1] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · have hpre : Safe ex (csenc (ckey (Q (V σ "v2"))) (ckey (Q (V σ "v1")))) := pre (dpre 63 0) (.head _)
            change Safe ex (Q (.app (sym "senc") [.app (sym "key") [V σ "v2"], .app (sym "key") [V σ "v1"]]))
            simpa only [Q_app, List.map_cons, List.map_nil] using hpre
          · trivial
        -- Unwrap thread (67..86)
        · -- rule 67
          intro q hq; change q ∈ [dconc 67 0] at hq; obtain rfl := List.mem_singleton.mp hq
          have hin : Safe ex (Q (.app (sym "pair") [V σ "h", .app (sym "pair") [.app (sym "senc") [V σ "m", V σ "k"], V σ "atts"]])) :=
            pre (dpre 67 1) (.tail _ (.head _))
          simp only [Q_app, List.map_cons, List.map_nil] at hin
          change safeNF (trKey ex) (usKey ex)
            (nf (cpair (Q (V σ "h")) (cpair (csenc (Q (V σ "m")) (Q (V σ "k"))) (Q (V σ "atts"))))) at hin
          simp only [nf_pair, safeNF_pair] at hin
          exact hin.2.1
        · -- rule 68
          intro q hq; change q ∈ [dconc 68 0, dact 68 0] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl <;> first | exact pre (dpre 68 0) (.head _) | trivial
        · -- rule 69
          intro q hq; change q ∈ [dconc 69 0, dact 69 0] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · have hs := pre (dpre 69 0) (.head _)
            have hact : row "IsIn" [Q (.app (sym "pair") [.pub (PubConst.const "obj"), V σ "h"]), Q (V σ "v")] ∈ (ex.seq[i]'fire.within).1.actions := by
              rw [fire.same]; exact List.mem_map_of_mem (f := Fact.inst E σ) (List.getElem_mem (l := (DR 69).actions) (n := 0) (by decide))
            obtain ⟨j, hj, hlt, hins⟩ := set_in_earlier adm θ sorted fire.within
              (built_pair (built_pub "obj") (fire.sorted ⟨"h", .msg⟩))
              (fire.sorted ⟨"v", .msg⟩) hact
            exact ⟨hs, insert_obj_of_inv (holds_insert_pair (earlier j hj hlt _ hins))⟩
          · trivial
        · -- rule 71
          intro q hq; change q ∈ [dconc 71 0, dact 71 0] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · have ⟨hs, hobj⟩ :
                Safe ex (csenc (Q (V σ "m")) (Q (V σ "k"))) ∧ ObjInv ex (nf (ckey (Q (V σ "v")))) (ctem (Q (V σ "v"))) :=
              pre (dpre 71 0) (.head _)
            let tv : M := .app (sym "tem") [V σ "v"]
            have htv : Msg.Built deep.sig tv := built_app1 "tem" (by decide) (fire.sorted ⟨"v", .msg⟩)
            have hact : row "Pred_can_unwrap"
                [Q (.app (sym "attwrap") [tv]), Q (.app (sym "attunwrap") [tv]), Q (.app (sym "attenc") [tv]),
                 Q (.app (sym "attdec") [tv]), Q (.app (sym "attsens") [tv]), Q (.app (sym "attextr") [tv]),
                 Q (.app (sym "atttrus") [tv]), Q (.app (sym "attwwt") [tv]), Q (.app (sym "attwt") [tv]),
                 Q (.app (sym "attut") [tv])] ∈ (ex.seq[i]'fire.within).1.actions := by
              rw [fire.same]; exact List.mem_map_of_mem (f := Fact.inst E σ) (List.getElem_mem (l := (DR 71).actions) (n := 0) (by decide))
            have hunw := pred_can_unwrap_of adm θ sorted fire.within
              (built_app1 "attwrap" (by decide) htv) (built_app1 "attunwrap" (by decide) htv)
              (built_app1 "attenc" (by decide) htv) (built_app1 "attdec" (by decide) htv)
              (built_app1 "attsens" (by decide) htv) (built_app1 "attextr" (by decide) htv)
              (built_app1 "atttrus" (by decide) htv) (built_app1 "attwwt" (by decide) htv)
              (built_app1 "attwt" (by decide) htv) (built_app1 "attut" (by decide) htv) hact
            have hunw' : nf (app "attunwrap" [ctem (Q (V σ "v"))]) = .pub "on".toUTF8 := by
              simpa only [tv, Q_app, List.map_cons, List.map_nil, nf_lit] using congrArg nf hunw
            rcases hobj with ⟨ha, htr⟩ | ⟨ha, _⟩ | ⟨ha, _⟩
            · exact ⟨hs, ha, htr⟩
            · exact (pub_ne (by decide) (hunw'.symm.trans ha.2.1)).elim
            · exact (pub_ne (by decide) (hunw'.symm.trans ha.2.1)).elim
          · trivial
        · -- rule 73
          intro q hq; change q ∈ [dconc 73 0, dact 73 0] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · have ⟨hs, ha, htr⟩ :
                Safe ex (csenc (Q (V σ "m")) (Q (V σ "k"))) ∧ IsTrAtts (ctem (Q (V σ "v"))) ∧
                IsTrNF ex (nf (ckey (Q (V σ "v")))) :=
              pre (dpre 73 0) (.head _)
            have hact : row "Pred_eq" [Q (.app (sym "key") [V σ "v"]), Q (V σ "k")] ∈ (ex.seq[i]'fire.within).1.actions := by
              rw [fire.same]; exact List.mem_map_of_mem (f := Fact.inst E σ) (List.getElem_mem (l := (DR 73).actions) (n := 0) (by decide))
            have heq := pred_eq_of adm θ sorted fire.within
              (built_app1 "key" (by decide) (fire.sorted ⟨"v", .msg⟩)) (fire.sorted ⟨"k", .msg⟩) hact
            have heq' : nf (ckey (Q (V σ "v"))) = nf (Q (V σ "k")) := by
              simpa only [Q_app, List.map_cons, List.map_nil] using congrArg nf heq
            rw [heq'] at htr
            change safeNF (trKey ex) (usKey ex) (nf (csenc (Q (V σ "m")) (Q (V σ "k")))) at hs
            rw [nf_senc] at hs
            exact ⟨safeNF_or_us_of_senc_tr hs htr, ha⟩
          · trivial
        · -- rule 75
          intro q hq; change q ∈ [dconc 75 0, dact 75 0] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · have ⟨hm, ha⟩ :
                (Safe ex (Q (V σ "m")) ∨ IsUsNF ex (nf (Q (V σ "m")))) ∧ IsTrAtts (ctem (Q (V σ "v"))) :=
              pre (dpre 75 0) (.head _)
            let ptr : M := .app (sym "attut") [.app (sym "tem") [V σ "v"]]
            have hptr : Msg.Built deep.sig ptr :=
              built_app1 "attut" (by decide) (built_app1 "tem" (by decide) (fire.sorted ⟨"v", .msg⟩))
            have hact : row "IsIn" [Q (.app (sym "pair") [.pub (PubConst.const "template"), ptr]), Q (V σ "ut")] ∈ (ex.seq[i]'fire.within).1.actions := by
              rw [fire.same]; exact List.mem_map_of_mem (f := Fact.inst E σ) (List.getElem_mem (l := (DR 75).actions) (n := 0) (by decide))
            obtain ⟨j, hj, hlt, hins⟩ := set_in_earlier adm θ sorted fire.within
              (built_pair (built_pub "template") hptr) (fire.sorted ⟨"ut", .msg⟩) hact
            have hinv := holds_insert_pair (earlier j hj hlt _ hins)
            simp only [ptr, Q_app, List.map_cons, List.map_nil] at hinv
            exact ⟨hm, insert_usage_of_inv ha.2.2.2.2.2.2.2.2.2 hinv⟩
          · trivial
        · -- rule 77
          intro q hq; change q ∈ [dconc 77 0, dact 77 0] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · have ⟨hm, hut⟩ :
                (Safe ex (Q (V σ "m")) ∨ IsUsNF ex (nf (Q (V σ "m")))) ∧ IsUsAtts (Q (V σ "ut")) :=
              pre (dpre 77 0) (.head _)
            have hact : row "Pred_permits"
                [Q (.app (sym "attwrap") [V σ "ut"]), Q (.app (sym "attunwrap") [V σ "ut"]),
                 Q (.app (sym "attenc") [V σ "ut"]), Q (.app (sym "attdec") [V σ "ut"]),
                 Q (.app (sym "attsens") [V σ "ut"]), Q (.app (sym "attextr") [V σ "ut"]),
                 Q (.app (sym "atttrus") [V σ "ut"]), Q (.app (sym "attwwt") [V σ "ut"]),
                 Q (.app (sym "attwt") [V σ "ut"]), Q (.app (sym "attut") [V σ "ut"]),
                 Q (.app (sym "attwrap") [V σ "atts"]), Q (.app (sym "attunwrap") [V σ "atts"]),
                 Q (.app (sym "attenc") [V σ "atts"]), Q (.app (sym "attdec") [V σ "atts"]),
                 Q (.app (sym "attsens") [V σ "atts"]), Q (.app (sym "attextr") [V σ "atts"]),
                 Q (.app (sym "atttrus") [V σ "atts"]), Q (.app (sym "attwwt") [V σ "atts"]),
                 Q (.app (sym "attwt") [V σ "atts"]), Q (.app (sym "attut") [V σ "atts"])] ∈ (ex.seq[i]'fire.within).1.actions := by
              rw [fire.same]; exact List.mem_map_of_mem (f := Fact.inst E σ) (List.getElem_mem (l := (DR 77).actions) (n := 0) (by decide))
            have ha := pred_permits_of adm θ sorted fire.within (fire.sorted ⟨"ut", .msg⟩) (fire.sorted ⟨"atts", .msg⟩) hact
              _ _ _ _ _ _ _ _ _ _ hut
            exact .inr (.inl ⟨ha, hm⟩)
          · trivial
        · -- rule 79
          intro q hq; change q ∈ [dconc 79 0] at hq; obtain rfl := List.mem_singleton.mp hq
          have hobj := pre (dpre 79 0) (.head _)
          obtain ⟨n, hn⟩ : ∃ n : FV, Q (V σ "h2") = Q (.fresh n) := pre (dpre 79 1) (.tail _ (.head _))
          have hfr : ⟨"Fr", false, [Q (.fresh n)]⟩ ∈ ((DR 79).inst E σ).premises := by
            rw [← hn]; exact List.mem_map_of_mem (f := Fact.inst E σ) (List.getElem_mem (l := (DR 79).premises) (n := 1) (by decide))
          have hnk := not_key_of_other_fr valid (r := DR 79) fire hfr (by decide)
          refine ⟨?_, hobj⟩
          change safeNF (trKey ex) (usKey ex) (nf (Q (V σ "h2")))
          rw [hn, nf_fresh, safeNF_fresh]; exact hnk
        · -- rule 80
          intro q hq; change q ∈ [dconc 80 0, dact 80 0] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          have ⟨hh2, hobj⟩ : Safe ex (Q (V σ "h2")) ∧ ObjInv ex (nf (Q (V σ "m"))) (Q (V σ "atts")) :=
            pre (dpre 80 0) (.head _)
          rcases hq with rfl | rfl
          · exact hh2
          · right; right; right
            refine ⟨nf (Q (V σ "h2")), ?_, ?_⟩
            · change nf (Q (.app (sym "pair") [.pub (PubConst.const "obj"), V σ "h2"])) = _
              rw [Q_app, List.map_cons, List.map_cons, List.map_nil, nf_pair, nf_lit]
            · change ObjInv ex (nf (ckey (Q (.app (sym "pair") [V σ "m", V σ "atts"]))))
                (ctem (Q (.app (sym "pair") [V σ "m", V σ "atts"])))
              simp only [Q_app, List.map_cons, List.map_nil]
              rw [nf_key_pair]
              rcases hobj with ⟨ha, htr⟩ | ⟨ha, hu⟩ | ⟨ha, hs⟩
              · exact .inl ⟨hasAtts_tem_pair ha, htr⟩
              · exact .inr (.inl ⟨hasAtts_tem_pair ha, hu⟩)
              · exact .inr (.inr ⟨hasAtts_tem_pair ha, hs⟩)
        · -- rule 81
          intro q hq; change q ∈ [dconc 81 0, dact 81 0, dact 81 1] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl <;> first | exact pre (dpre 81 0) (.head _) | trivial
        · -- rule 82
          intro q hq; change q ∈ [dconc 82 0, dact 82 0, dact 82 1] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl <;> first | exact pre (dpre 82 0) (.head _) | trivial
        · -- rule 83
          intro q hq; change q ∈ [dconc 83 0, dact 83 0, dact 83 1] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl <;> first | exact pre (dpre 83 0) (.head _) | trivial
        · -- rule 84
          intro q hq; change q ∈ [dconc 84 0, dact 84 0, dact 84 1] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl <;> first | exact pre (dpre 84 0) (.head _) | trivial
        · -- rule 85
          intro q hq; change q ∈ [dconc 85 0, dact 85 0, dact 85 1] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl <;> first | exact pre (dpre 85 0) (.head _) | trivial
        · -- rule 86
          intro q hq; change q ∈ [dconc 86 0, dconc 86 1] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl <;> first | exact pre (dpre 86 0) (.head _) | trivial
        -- GetKeyValue thread (93..98)
        · -- rule 93
          intro q hq; change q ∈ [dconc 93 0, dact 93 0] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · have hact : row "IsIn" [Q (.app (sym "pair") [.pub (PubConst.const "obj"), V σ "h"]), Q (V σ "v")] ∈ (ex.seq[i]'fire.within).1.actions := by
              rw [fire.same]; exact List.mem_map_of_mem (f := Fact.inst E σ) (List.getElem_mem (l := (DR 93).actions) (n := 0) (by decide))
            obtain ⟨j, hj, hlt, hins⟩ := set_in_earlier adm θ sorted fire.within
              (built_pair (built_pub "obj") (fire.sorted ⟨"h", .msg⟩))
              (fire.sorted ⟨"v", .msg⟩) hact
            exact insert_obj_of_inv (holds_insert_pair (earlier j hj hlt _ hins))
          · trivial
        · -- rule 95
          intro q hq; change q ∈ [dconc 95 0, dact 95 0] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · have hobj := pre (dpre 95 0) (.head _)
            let tv : M := .app (sym "tem") [V σ "v"]
            have htv : Msg.Built deep.sig tv := built_app1 "tem" (by decide) (fire.sorted ⟨"v", .msg⟩)
            have hact : row "Pred_can_get_keyvalue"
                [Q (.app (sym "attwrap") [tv]), Q (.app (sym "attunwrap") [tv]), Q (.app (sym "attenc") [tv]),
                 Q (.app (sym "attdec") [tv]), Q (.app (sym "attsens") [tv]), Q (.app (sym "attextr") [tv]),
                 Q (.app (sym "atttrus") [tv]), Q (.app (sym "attwwt") [tv]), Q (.app (sym "attwt") [tv]),
                 Q (.app (sym "attut") [tv])] ∈ (ex.seq[i]'fire.within).1.actions := by
              rw [fire.same]; exact List.mem_map_of_mem (f := Fact.inst E σ) (List.getElem_mem (l := (DR 95).actions) (n := 0) (by decide))
            have hget := pred_can_get_keyvalue_of adm θ sorted fire.within
              (built_app1 "attwrap" (by decide) htv) (built_app1 "attunwrap" (by decide) htv)
              (built_app1 "attenc" (by decide) htv) (built_app1 "attdec" (by decide) htv)
              (built_app1 "attsens" (by decide) htv) (built_app1 "attextr" (by decide) htv)
              (built_app1 "atttrus" (by decide) htv) (built_app1 "attwwt" (by decide) htv)
              (built_app1 "attwt" (by decide) htv) (built_app1 "attut" (by decide) htv) hact
            have hget' : nf (app "attsens" [ctem (Q (V σ "v"))]) = .pub "off".toUTF8 := by
              simpa only [tv, Q_app, List.map_cons, List.map_nil, nf_lit] using congrArg nf hget
            rcases hobj with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨_, hs⟩
            · exact (pub_ne (by decide) (hget'.symm.trans ha.2.2.2.2.1)).elim
            · exact (pub_ne (by decide) (hget'.symm.trans ha.2.2.2.2.1)).elim
            · exact hs
          · trivial
        · -- rule 97
          intro q hq; change q ∈ [dconc 97 0, dact 97 0, dact 97 1] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl <;> first | exact pre (dpre 97 0) (.head _) | trivial
        · -- rule 98
          intro q hq; change q ∈ [dconc 98 0, dconc 98 1] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · have hpre : Safe ex (ckey (Q (V σ "v"))) := pre (dpre 98 0) (.head _)
            change Safe ex (Q (.app (sym "key") [V σ "v"]))
            simpa only [Q_app, List.map_cons, List.map_nil] using hpre
          · trivial
      · have hmem := List.all_eq_true.mp other_rules_unconstrained idx (List.mem_range.mpr hidx)
        rw [decide_eq_false hm, Bool.false_or, List.getElem?_eq_getElem hidx] at hmem
        exact (hu hmem).elim
    · -- Message deduction rules
      unfold messageDeductionRules at hded
      have hd : destKRules deep.sig = [] := by decide +kernel
      have hm : deep.sig.multiset = false := by decide +kernel
      have ha : deep.sig.ac = [] := by decide +kernel
      have hn : deep.sig.nat = false := by decide +kernel
      simp only [hd, hm, ha, hn, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.map_nil,
        List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map, List.mem_filter] at hded
      rcases hded with (rfl | rfl | rfl | rfl) | ⟨f, ⟨_, _⟩, rfl⟩
      · -- outRule
        intro q hq; obtain rfl := List.mem_singleton.mp hq
        exact pre outRule.premises[0] (.head _)
      · -- inRule
        intro q hq
        change q ∈ [inRule.conclusions[0], inRule.actions[0]] at hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> exact pre inRule.premises[0] (.head _)
      · -- freshKRule
        intro q hq; obtain rfl := List.mem_singleton.mp hq
        obtain ⟨n, hn⟩ := fire.sorted ⟨"x", .fresh⟩
        have hfx : Q (F σ "x") = Q (.fresh n) := by unfold F; rw [hn]
        have hfr : ⟨"Fr", false, [Q (.fresh n)]⟩ ∈ (freshKRule.inst E σ).premises := by
          rw [← hfx]; exact List.mem_map_of_mem (.head _)
        have hnk := not_key_of_other_fr valid fire hfr (by decide)
        change safeNF (trKey ex) (usKey ex) (nf (Q (F σ "x")))
        rw [hfx, nf_fresh, safeNF_fresh]; exact hnk
      · -- pubKRule
        intro q hq; obtain rfl := List.mem_singleton.mp hq
        obtain ⟨c, hc⟩ := fire.sorted ⟨"x", .pub⟩
        change safeNF (trKey ex) (usKey ex) (nf (Q (P σ "x")))
        unfold P; rw [hc, nf_pub]; exact safeNF_pub
      · -- appKRule f
        intro q hq; obtain rfl := List.mem_singleton.mp hq
        let ts : List TheoryTerm := (List.range f.arity).map (fun k => Term.var (deductionArgVar k))
        have hsub : Term.substList Empty.elim (fun s => Term.pub (PubConst.const s)) σ ts =
            ts.map (Term.inst σ) := by
          clear hq pre fire
          induction ts with
          | nil => rfl
          | cons t rest ih' => simp only [Term.substList, List.map_cons, Term.inst, ih']
        have happ : field 0 ((⟨"K", true, [.app f.name ts]⟩ : Fact TheoryTerm).inst E σ) =
            MsgE.applySym f.name (ts.map (fun t => Q (t.inst σ))) := by
          simp only [field, Fact.inst, Term.inst, Term.subst, List.map_cons, List.map_nil,
            List.getElem?_cons_zero, Option.getD_some]
          rw [Msg.cls_app, hsub, List.map_map]; rfl
        change Safe ex _
        rw [happ]; unfold Safe; rw [nf_applySym]
        apply safeNF_nfOp
        intro x hx
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
        exact pre ⟨"K", true, [t]⟩ (List.mem_map.mpr ⟨t, ht, rfl⟩)
  · -- freshRule
    obtain rfl := List.mem_singleton.mp hfr
    intro q hq; obtain rfl := List.mem_singleton.mp hq
    obtain ⟨n, hn⟩ := fire.sorted ⟨"x", .fresh⟩
    exact ⟨n, congrArg Q hn⟩

theorem obj_attut_ne {ex : Exe} (valid : Valid ex) (adm : deep.Admits ex.trace)
    (θ : Valuation FV PV) (sorted : θ.RespectsSorts deep.sig)
    {t : Rat} {h k w u e d s ex' tr wwt wt : M} {target : String}
    (hne1 : target.toUTF8 ≠ "usage".toUTF8) (hne2 : target.toUTF8 ≠ "undef".toUTF8)
    (hact : ex.trace.actionOccursAt
      (row "Insert" [cpair (lit "obj") (Q h),
        cpair (Q k) (cpair (Q w) (cpair (Q u) (cpair (Q e) (cpair (Q d)
          (cpair (Q s) (cpair (Q ex') (cpair (Q tr) (cpair (Q wwt) (cpair (Q wt) (lit target))))))))))]) t) :
    False := by
  have hinv : InsertInv ex (cpair (lit "obj") (Q h))
      (cpair (Q k) (cpair (Q w) (cpair (Q u) (cpair (Q e) (cpair (Q d)
        (cpair (Q s) (cpair (Q ex') (cpair (Q tr) (cpair (Q wwt) (cpair (Q wt) (lit target))))))))))) :=
    strong_action_invariant valid (Holds ex) (fun f m ea pr => step_holds valid adm θ sorted f m ea pr) hact
  have hobj := insert_obj_of_inv hinv
  have hut : nf (app "attut" [ctem (cpair (Q k) (cpair (Q w) (cpair (Q u) (cpair (Q e) (cpair (Q d)
      (cpair (Q s) (cpair (Q ex') (cpair (Q tr) (cpair (Q wwt) (cpair (Q wt) (lit target)))))))))))]) = .pub target.toUTF8 := by
    rw [nf_app]; simp [nf_tem_pair, nf_pair, nf_lit, nfOp]
  rcases hobj with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩
  · exact pub_ne hne1 (hut.symm.trans ha.2.2.2.2.2.2.2.2.2)
  · exact pub_ne hne2 (hut.symm.trans ha.2.2.2.2.2.2.2.2.2)
  · exact pub_ne hne2 (hut.symm.trans ha.2.2.2.2.2.2.2.2.2)

theorem obj_attwt_ne {ex : Exe} (valid : Valid ex) (adm : deep.Admits ex.trace)
    (θ : Valuation FV PV) (sorted : θ.RespectsSorts deep.sig)
    {t : Rat} {h k w u e d s ex' tr wwt ut : M} {target : String}
    (hne1 : target.toUTF8 ≠ "usage".toUTF8) (hne2 : target.toUTF8 ≠ "undef".toUTF8)
    (hact : ex.trace.actionOccursAt
      (row "Insert" [cpair (lit "obj") (Q h),
        cpair (Q k) (cpair (Q w) (cpair (Q u) (cpair (Q e) (cpair (Q d)
          (cpair (Q s) (cpair (Q ex') (cpair (Q tr) (cpair (Q wwt) (cpair (lit target) (Q ut))))))))))]) t) :
    False := by
  have hinv : InsertInv ex (cpair (lit "obj") (Q h))
      (cpair (Q k) (cpair (Q w) (cpair (Q u) (cpair (Q e) (cpair (Q d)
        (cpair (Q s) (cpair (Q ex') (cpair (Q tr) (cpair (Q wwt) (cpair (lit target) (Q ut))))))))))) :=
    strong_action_invariant valid (Holds ex) (fun f m ea pr => step_holds valid adm θ sorted f m ea pr) hact
  have hobj := insert_obj_of_inv hinv
  have hwt : nf (app "attwt" [ctem (cpair (Q k) (cpair (Q w) (cpair (Q u) (cpair (Q e) (cpair (Q d)
      (cpair (Q s) (cpair (Q ex') (cpair (Q tr) (cpair (Q wwt) (cpair (lit target) (Q ut)))))))))))]) = .pub target.toUTF8 := by
    rw [nf_app]; simp [nf_tem_pair, nf_pair, nf_lit, nfOp]
  rcases hobj with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩
  · exact pub_ne hne1 (hwt.symm.trans ha.2.2.2.2.2.2.2.2.1)
  · exact pub_ne hne2 (hwt.symm.trans ha.2.2.2.2.2.2.2.2.1)
  · exact pub_ne hne2 (hwt.symm.trans ha.2.2.2.2.2.2.2.2.1)

end
end PKCS11TemplatePolicy.Proofs

namespace PKCS11TemplatePolicy
open Tamarin.Semantics PKCS11TemplatePolicy.Proofs

theorem trusted_as_ut_impossible_proof : trusted_as_ut_impossible := by
  intro tr adm θ sorted hex
  simp only [Sat] at hex
  rcases hex with ⟨h, _, k, _, w, _, u, _, e, _, d, _, s, _, ex', _, tr', _, wwt, _, wt, _, t, hact⟩
  obtain ⟨exe, ok, rfl⟩ := adm.1
  have hact' : exe.trace.actionOccursAt
      (row "Insert" [cpair (lit "obj") (Q h),
        cpair (Q k) (cpair (Q w) (cpair (Q u) (cpair (Q e) (cpair (Q d)
          (cpair (Q s) (cpair (Q ex') (cpair (Q tr') (cpair (Q wwt) (cpair (Q wt) (lit "trusted"))))))))))]) t := by
    simpa [Fact.inst, Term.inst, Term.subst, Term.substList, Valuation.updMsg, Valuation.updTime, Q_app] using hact
  exact obj_attut_ne ok adm.2 θ sorted (by decide) (by decide) hact'

theorem untrusted_as_ut_impossible_proof : untrusted_as_ut_impossible := by
  intro tr adm θ sorted hex
  simp only [Sat] at hex
  rcases hex with ⟨h, _, k, _, w, _, u, _, e, _, d, _, s, _, ex', _, tr', _, wwt, _, wt, _, t, hact⟩
  obtain ⟨exe, ok, rfl⟩ := adm.1
  have hact' : exe.trace.actionOccursAt
      (row "Insert" [cpair (lit "obj") (Q h),
        cpair (Q k) (cpair (Q w) (cpair (Q u) (cpair (Q e) (cpair (Q d)
          (cpair (Q s) (cpair (Q ex') (cpair (Q tr') (cpair (Q wwt) (cpair (Q wt) (lit "untrusted"))))))))))]) t := by
    simpa [Fact.inst, Term.inst, Term.subst, Term.substList, Valuation.updMsg, Valuation.updTime, Q_app] using hact
  exact obj_attut_ne ok adm.2 θ sorted (by decide) (by decide) hact'

theorem untrusted_as_wt_impossible_proof : untrusted_as_wt_impossible := by
  intro tr adm θ sorted hex
  simp only [Sat] at hex
  rcases hex with ⟨h, _, k, _, w, _, u, _, e, _, d, _, s, _, ex', _, tr', _, wwt, _, ut, _, t, hact⟩
  obtain ⟨exe, ok, rfl⟩ := adm.1
  have hact' : exe.trace.actionOccursAt
      (row "Insert" [cpair (lit "obj") (Q h),
        cpair (Q k) (cpair (Q w) (cpair (Q u) (cpair (Q e) (cpair (Q d)
          (cpair (Q s) (cpair (Q ex') (cpair (Q tr') (cpair (Q wwt) (cpair (lit "untrusted") (Q ut))))))))))]) t := by
    simpa [Fact.inst, Term.inst, Term.subst, Term.substList, Valuation.updMsg, Valuation.updTime, Q_app] using hact
  exact obj_attwt_ne ok adm.2 θ sorted (by decide) (by decide) hact'

theorem trusted_as_wt_impossible_proof : trusted_as_wt_impossible := by
  intro tr adm θ sorted hex
  simp only [Sat] at hex
  rcases hex with ⟨h, _, k, _, w, _, u, _, e, _, d, _, s, _, ex', _, tr', _, wwt, _, ut, _, t, hact⟩
  obtain ⟨exe, ok, rfl⟩ := adm.1
  have hact' : exe.trace.actionOccursAt
      (row "Insert" [cpair (lit "obj") (Q h),
        cpair (Q k) (cpair (Q w) (cpair (Q u) (cpair (Q e) (cpair (Q d)
          (cpair (Q s) (cpair (Q ex') (cpair (Q tr') (cpair (Q wwt) (cpair (lit "trusted") (Q ut))))))))))]) t := by
    simpa [Fact.inst, Term.inst, Term.subst, Term.substList, Valuation.updMsg, Valuation.updTime, Q_app] using hact
  exact obj_attwt_ne ok adm.2 θ sorted (by decide) (by decide) hact'

theorem cannot_obtain_key_proof : cannot_obtain_key := by
  intro tr adm θ sorted hex
  simp only [Sat] at hex
  rcases hex with ⟨i, j, h, _, k, _, hnk, hk⟩
  obtain ⟨exe, ok, rfl⟩ := adm.1
  have hnk' : exe.trace.actionOccursAt (row "NewKey" [Q h, Q k, lit "on"]) i := by
    simpa [Fact.inst, Term.inst, Term.subst, Term.substList, Valuation.updMsg, Valuation.updTime, Q_app] using hnk
  have hk' : exe.trace.actionOccursAt (row "K" [Q k]) j := by
    simpa [Fact.inst, Term.inst, Term.subst, Term.substList, Valuation.updMsg, Valuation.updTime, Q_app] using hk
  have hns : ¬ Safe exe (Q k) :=
    (strong_action_invariant ok (Holds exe) (fun f m ea pr => step_holds ok adm.2 θ sorted f m ea pr) hnk') rfl
  have hs : Safe exe (Q k) :=
    strong_action_invariant ok (Holds exe) (fun f m ea pr => step_holds ok adm.2 θ sorted f m ea pr) hk'
  exact hns hs

end PKCS11TemplatePolicy
