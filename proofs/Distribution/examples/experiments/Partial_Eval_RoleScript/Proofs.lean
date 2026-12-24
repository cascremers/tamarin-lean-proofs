import Distribution.examples.experiments.Partial_Eval_RoleScript.Theory
import TamarinDyLean.ProtocolProofs.ExecutionInvariant
import TamarinDyLean.ProtocolProofs.EquationModel
import TamarinDyLean.ProtocolProofs.QuotientApplication

namespace RoleScript.Proofs
open Tamarin.Semantics
open Classical
noncomputable section

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev E := deep.sig.equations
abbrev C := MsgE FV PV E
abbrev M := Msg FV PV
abbrev Q : M → C := Msg.cls E
abbrev GS := GSubst FV PV
abbrev F (σ : GS) (s : String) : M := σ ⟨s, .fresh⟩
abbrev V (σ : GS) (s : String) : M := σ ⟨s, .msg⟩
abbrev P (σ : GS) (s : String) : M := σ ⟨s, .pub⟩
abbrev lit (s : String) : C := Q (.pub s.toUTF8)
abbrev app (f : String) (xs : List C) : C := MsgE.applySym (FunctionSymbolName.mk f) xs
abbrev cpair (a b : C) : C := app "pair" [a, b]
abbrev caenc (m k : C) : C := app "aenc" [m, k]
abbrev cpk (k : C) : C := app "pk" [k]
abbrev cpseq (h t : C) : C := app "pseq" [h, t]
abbrev cpzero : C := app "pzero" []
abbrev cpgen (n : C) : C := app "pgen" [n]
abbrev cpsend (m : C) : C := app "psend" [m]
abbrev cprecv (m : C) : C := app "precv" [m]
abbrev cpsecret (a b s : C) : C := app "psecret" [a, b, s]
abbrev cpgetPk (a p : C) : C := app "pgetPk" [a, p]
abbrev cpgetSk (a s : C) : C := app "pgetSk" [a, s]

abbrev Rules := deep.protocolAndDeductionRules
abbrev Exe := Execution FV PV E
abbrev Fire (ex : Exe) := Execution.Fired deep ex
abbrev Valid (ex : Exe) := ex.Valid deep.sig Rules
abbrev row (s : String) (xs : List C) : GFact FV PV E := ⟨s, false, xs⟩
abbrev field (i : Nat) (f : GFact FV PV E) : C := f.args[i]?.getD (lit "missing")

theorem Q_app (f : FunctionSymbolName) (xs : List M) :
    Q (.app f xs) = MsgE.applySym f (xs.map Q) :=
  Msg.cls_app f xs

theorem clean : Rules.all (fun r => r.conclusions.all (·.name != "Fr")) = true := by decide +kernel

theorem noFrConc : ∀ r ∈ Rules, ∀ f ∈ r.conclusions, f.name ≠ "Fr" := fun r hr f hf =>
  bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp clean r hr) f hf)

/-! ## Normal-form algebra for constructor injectivity and disjointness -/

inductive NF where
  | fresh (n : FV)
  | pub (p : PV)
  | app (f : String) (xs : List NF)

def nfOp (f : FunctionSymbolName) (xs : List NF) : NF :=
  match f.text, xs with
  | "fst", [.app "pair" [a, _]] => a
  | "snd", [.app "pair" [_, b]] => b
  | "adec", [.app "aenc" [m, .app "pk" [k]], k'] =>
      if k = k' then m else .app "adec" [.app "aenc" [m, .app "pk" [k]], k']
  | s, xs => .app s xs

def nfModel : EquationModel FV PV NF := ⟨.fresh, .pub, nfOp⟩

theorem nfModel_respects : nfModel.Respects E := by
  intro e he σ
  repeat' first | exact (List.not_mem_nil he).elim | obtain rfl | he := List.mem_cons.mp he
  all_goals first | rfl | exact ite_eq_left_iff.mpr (fun h => absurd rfl h)

abbrev nf : C → NF := nfModel.onClass nfModel_respects

def nfToC : NF → C
  | .fresh n => Q (.fresh n)
  | .pub p => Q (.pub p)
  | .app f xs => app f (xs.map nfToC)

theorem fst_pair_eq (a b : C) : app "fst" [cpair a b] = a := by
  induction a using Quot.ind with | _ a =>
  induction b using Quot.ind with | _ b =>
  have h1 : cpair (Q a) (Q b) = Q (.app (FunctionSymbolName.mk "pair") [a, b]) :=
    (Q_app (FunctionSymbolName.mk "pair") [a, b]).symm
  have h2 : app "fst" [Q (.app (FunctionSymbolName.mk "pair") [a, b])] =
      Q (.app (FunctionSymbolName.mk "fst") [.app (FunctionSymbolName.mk "pair") [a, b]]) :=
    (Q_app (FunctionSymbolName.mk "fst") [.app (FunctionSymbolName.mk "pair") [a, b]]).symm
  change app "fst" [cpair (Q a) (Q b)] = Q a
  rw [h1, h2]
  exact Msg.cls_eq_iff.mpr (EqE.inst (List.getElem_mem (l := E) (n := 0) (by decide)) (fun i => if i = 0 then a else b))

theorem snd_pair_eq (a b : C) : app "snd" [cpair a b] = b := by
  induction a using Quot.ind with | _ a =>
  induction b using Quot.ind with | _ b =>
  have h1 : cpair (Q a) (Q b) = Q (.app (FunctionSymbolName.mk "pair") [a, b]) :=
    (Q_app (FunctionSymbolName.mk "pair") [a, b]).symm
  have h2 : app "snd" [Q (.app (FunctionSymbolName.mk "pair") [a, b])] =
      Q (.app (FunctionSymbolName.mk "snd") [.app (FunctionSymbolName.mk "pair") [a, b]]) :=
    (Q_app (FunctionSymbolName.mk "snd") [.app (FunctionSymbolName.mk "pair") [a, b]]).symm
  change app "snd" [cpair (Q a) (Q b)] = Q b
  rw [h1, h2]
  exact Msg.cls_eq_iff.mpr (EqE.inst (List.getElem_mem (l := E) (n := 1) (by decide)) (fun i => if i = 0 then a else b))

theorem adec_aenc_eq (m k : C) : app "adec" [caenc m (cpk k), k] = m := by
  induction m using Quot.ind with | _ m =>
  induction k using Quot.ind with | _ k =>
  have hpk : cpk (Q k) = Q (.app (FunctionSymbolName.mk "pk") [k]) :=
    (Q_app (FunctionSymbolName.mk "pk") [k]).symm
  have hae : caenc (Q m) (Q (.app (FunctionSymbolName.mk "pk") [k])) =
      Q (.app (FunctionSymbolName.mk "aenc") [m, .app (FunctionSymbolName.mk "pk") [k]]) :=
    (Q_app (FunctionSymbolName.mk "aenc") [m, .app (FunctionSymbolName.mk "pk") [k]]).symm
  have had : app "adec" [Q (.app (FunctionSymbolName.mk "aenc") [m, .app (FunctionSymbolName.mk "pk") [k]]), Q k] =
      Q (.app (FunctionSymbolName.mk "adec") [.app (FunctionSymbolName.mk "aenc") [m, .app (FunctionSymbolName.mk "pk") [k]], k]) :=
    (Q_app (FunctionSymbolName.mk "adec") [.app (FunctionSymbolName.mk "aenc") [m, .app (FunctionSymbolName.mk "pk") [k]], k]).symm
  change app "adec" [caenc (Q m) (cpk (Q k)), Q k] = Q m
  rw [hpk, hae, had]
  exact Msg.cls_eq_iff.mpr (EqE.inst (List.getElem_mem (l := E) (n := 2) (by decide)) (fun i => if i = 0 then m else k))

theorem nfToC_nfOp (f : FunctionSymbolName) (ys : List NF) :
    nfToC (nfOp f ys) = MsgE.applySym f (ys.map nfToC) := by
  have hf : FunctionSymbolName.mk f.text = f := by cases f; rfl
  rw [← hf]
  unfold nfOp
  split
  · rename_i a b hft
    rw [hft]; simpa [nfToC, cpair, app] using (fst_pair_eq (nfToC a) (nfToC b)).symm
  · rename_i a b hft
    rw [hft]; simpa [nfToC, cpair, app] using (snd_pair_eq (nfToC a) (nfToC b)).symm
  · rename_i m k k' hft
    rw [hft]
    by_cases hk : k = k'
    · subst hk; simpa [nfToC, caenc, cpk, app] using (adec_aenc_eq (nfToC m) (nfToC k)).symm
    · simp [hk, nfToC, app]
  · simp only [nfToC, app, hf]

theorem nfToC_nf (x : C) : nfToC (nf x) = x := by
  induction x using Quot.ind with | _ t =>
  change nfToC (nfModel.eval t) = Q t
  induction t using Msg.ind with
  | hfresh n => simp [EquationModel.eval, nfModel, nfToC]
  | hpub p => simp [EquationModel.eval, nfModel, nfToC]
  | happ f xs ih =>
    have ih' : (nfModel.evalList xs).map nfToC = xs.map Q := by
      rw [EquationModel.evalList_eq_map, List.map_map]
      exact List.map_congr_left fun a ha => ih a ha
    rw [Q_app, ← ih']
    exact nfToC_nfOp f (nfModel.evalList xs)

theorem nf_inj {x y : C} (h : nf x = nf y) : x = y := by
  rw [← nfToC_nf x, ← nfToC_nf y, h]

theorem lift_cls (xs : List C) : ∃ ts : List M, xs = ts.map Q := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons c cs ih =>
    obtain ⟨t, rfl⟩ := Quot.exists_rep c
    obtain ⟨ts, rfl⟩ := ih
    exact ⟨t :: ts, rfl⟩

theorem nf_app_free {f : String} (hf : f ≠ "fst" ∧ f ≠ "snd" ∧ f ≠ "adec") (xs : List C) :
    nf (app f xs) = .app f (xs.map nf) := by
  obtain ⟨ts, rfl⟩ := lift_cls xs
  have hq : app f (ts.map Q) = Q (.app (FunctionSymbolName.mk f) ts) :=
    (Q_app (FunctionSymbolName.mk f) ts).symm
  rw [hq]
  change nfOp (FunctionSymbolName.mk f) (nfModel.evalList ts) = .app f ((ts.map Q).map nf)
  rw [EquationModel.evalList_eq_map, List.map_map]
  rcases hf with ⟨h1, h2, h3⟩
  unfold nfOp
  split
  · contradiction
  · contradiction
  · contradiction
  · rfl

theorem app_free_inj {f : String} (hf : f ≠ "fst" ∧ f ≠ "snd" ∧ f ≠ "adec") {xs ys : List C}
    (h : app f xs = app f ys) : xs = ys := by
  have hnf := congrArg nf h
  rw [nf_app_free hf xs, nf_app_free hf ys] at hnf
  have hm := (NF.app.inj hnf).2
  clear h hnf
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at hm
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at hm
      rw [nf_inj hm.1, ih hm.2]

theorem app_free_ne {f g : String} (hf : f ≠ "fst" ∧ f ≠ "snd" ∧ f ≠ "adec")
    (hg : g ≠ "fst" ∧ g ≠ "snd" ∧ g ≠ "adec") (hne : f ≠ g) {xs ys : List C} :
    app f xs ≠ app g ys := by
  intro h
  have hnf := congrArg nf h
  rw [nf_app_free hf xs, nf_app_free hg ys] at hnf
  exact hne (NF.app.inj hnf).1

theorem lit_ne {a b : String} (h : a.toUTF8 ≠ b.toUTF8) : lit a ≠ lit b := fun eq =>
  h (NF.pub.inj (congrArg nf eq))

theorem pair_inj {a b c d : C} (h : cpair a b = cpair c d) : a = c ∧ b = d := by
  have := app_free_inj (by decide) h; simpa using this
theorem pseq_inj {a b c d : C} (h : cpseq a b = cpseq c d) : a = c ∧ b = d := by
  have := app_free_inj (by decide) h; simpa using this
theorem pgen_inj {a b : C} (h : cpgen a = cpgen b) : a = b := by
  have := app_free_inj (by decide) h; simpa using this
theorem psend_inj {a b : C} (h : cpsend a = cpsend b) : a = b := by
  have := app_free_inj (by decide) h; simpa using this
theorem precv_inj {a b : C} (h : cprecv a = cprecv b) : a = b := by
  have := app_free_inj (by decide) h; simpa using this
theorem psecret_inj {a b c d e f : C} (h : cpsecret a b c = cpsecret d e f) :
    a = d ∧ b = e ∧ c = f := by
  have := app_free_inj (by decide) h; simpa using this
theorem pgetPk_inj {a b c d : C} (h : cpgetPk a b = cpgetPk c d) : a = c ∧ b = d := by
  have := app_free_inj (by decide) h; simpa using this
theorem pgetSk_inj {a b c d : C} (h : cpgetSk a b = cpgetSk c d) : a = c ∧ b = d := by
  have := app_free_inj (by decide) h; simpa using this
theorem aenc_inj {a b c d : C} (h : caenc a b = caenc c d) : a = c ∧ b = d := by
  have := app_free_inj (by decide) h; simpa using this
theorem pk_inj {a b : C} (h : cpk a = cpk b) : a = b := by
  have := app_free_inj (by decide) h; simpa using this

theorem ne_head {f g : String} (hf : f ≠ "fst" ∧ f ≠ "snd" ∧ f ≠ "adec")
    (hg : g ≠ "fst" ∧ g ≠ "snd" ∧ g ≠ "adec") (hne : f ≠ g)
    {xs ys : List C} {t1 t2 : C} (h : cpseq (app f xs) t1 = cpseq (app g ys) t2) : False :=
  app_free_ne hf hg hne (pseq_inj h).1

/-! ## Secrecy algebraic model for pairing and asymmetric encryption -/

inductive Val where
  | atom (c : C) (safe : Prop)
  | pair (l r : Val)
  | pk (k : Val)
  | aenc (m k : Val)

def Val.cls : Val → C
  | .atom c _ => c
  | .pair l r => cpair l.cls r.cls
  | .pk k => cpk k.cls
  | .aenc m k => caenc m.cls k.cls

def Val.safe (allow : C → C → Prop) : Val → Prop
  | .atom _ s => s
  | .pair l r => l.safe allow ∧ r.safe allow
  | .pk _ => True
  | .aenc m (.pk sk) => m.safe allow ∨ allow sk.cls m.cls
  | .aenc m k => m.safe allow ∧ k.safe allow

structure Policy where
  protected_ : C → Prop
  allowed : C → C → Prop
  allowed_fresh : ∀ sk m, allowed sk m → ∃ v : FV, sk = Q (.fresh v) ∧ protected_ (Q (.fresh v))

namespace Policy
variable (p : Policy)

def op (f : FunctionSymbolName) (xs : List Val) : Val :=
  match f.text, xs with
  | "pair", [a, b] => .pair a b
  | "fst", [a] => match a with | .pair l _ => l | _ => .atom (app "fst" [a.cls]) (a.safe p.allowed)
  | "snd", [a] => match a with | .pair _ r => r | _ => .atom (app "snd" [a.cls]) (a.safe p.allowed)
  | "pk", [a] => .pk a
  | "aenc", [m, k] => .aenc m k
  | "adec", [c, k] =>
      match c with
      | .aenc m (.pk sk) =>
          if sk.cls = k.cls then m else .atom (app "adec" [c.cls, k.cls]) (c.safe p.allowed ∧ k.safe p.allowed)
      | _ => .atom (app "adec" [c.cls, k.cls]) (c.safe p.allowed ∧ k.safe p.allowed)
  | s, xs => .atom (app s (xs.map Val.cls)) (∀ x ∈ xs, x.safe p.allowed)

def model : EquationModel FV PV Val :=
  ⟨fun n => .atom (Q (.fresh n)) (¬ p.protected_ (Q (.fresh n))),
   fun c => .atom (Q (.pub c)) True,
   p.op⟩

theorem respects : p.model.Respects E := by
  intro e he σ
  repeat' first | exact (List.not_mem_nil he).elim | obtain rfl | he := List.mem_cons.mp he
  all_goals first | rfl | exact ite_eq_left_iff.mpr (fun h => absurd rfl h)

abbrev val : C → Val := p.model.onClass p.respects
def Safe (x : C) : Prop := (p.val x).safe p.allowed

theorem op_cls (f : FunctionSymbolName) (ys : List Val) :
    (p.op f ys).cls = MsgE.applySym f (ys.map Val.cls) := by
  have hf : FunctionSymbolName.mk f.text = f := by cases f; rfl
  rw [← hf]
  unfold op
  split
  · rename_i _ _ hft; rw [hft]; rfl
  · rename_i a hft
    rw [hft]
    cases a with
    | pair l r => simpa [Val.cls, cpair, app] using (fst_pair_eq l.cls r.cls).symm
    | atom _ _ | pk _ | aenc _ _ => rfl
  · rename_i a hft
    rw [hft]
    cases a with
    | pair l r => simpa [Val.cls, cpair, app] using (snd_pair_eq l.cls r.cls).symm
    | atom _ _ | pk _ | aenc _ _ => rfl
  · rename_i _ hft; rw [hft]; rfl
  · rename_i _ _ hft; rw [hft]; rfl
  · rename_i c k hft
    rw [hft]
    cases c with
    | aenc m ck =>
      cases ck with
      | pk sk =>
        dsimp only
        by_cases hk : sk.cls = k.cls
        · simp only [hk, ↓reduceIte]
          simpa [Val.cls, caenc, cpk, app, hk] using (adec_aenc_eq m.cls k.cls).symm
        · simp [hk, Val.cls, app]
      | atom _ _ | pair _ _ | aenc _ _ => rfl
    | atom _ _ | pair _ _ | pk _ => rfl
  · simp only [Val.cls, app, hf]

theorem val_cls (x : C) : (p.val x).cls = x := by
  induction x using Quot.ind with | _ t =>
  change (p.model.eval t).cls = Q t
  induction t using Msg.ind with
  | hfresh n => rfl
  | hpub c => rfl
  | happ f xs ih =>
    have ih' : (p.model.evalList xs).map Val.cls = xs.map Q := by
      rw [EquationModel.evalList_eq_map, List.map_map]
      exact List.map_congr_left fun a ha => ih a ha
    rw [Q_app, ← ih']
    exact p.op_cls f (p.model.evalList xs)

theorem val_app (f : String) (xs : List C) : p.val (app f xs) = p.op (FunctionSymbolName.mk f) (xs.map p.val) := by
  obtain ⟨ts, rfl⟩ := lift_cls xs
  have hq : app f (ts.map Q) = Q (.app (FunctionSymbolName.mk f) ts) :=
    (Q_app (FunctionSymbolName.mk f) ts).symm
  rw [hq]
  change p.op (FunctionSymbolName.mk f) (p.model.evalList ts) = p.op (FunctionSymbolName.mk f) ((ts.map Q).map p.val)
  rw [EquationModel.evalList_eq_map, List.map_map]; rfl

theorem safe_pub (c : PV) : p.Safe (Q (.pub c)) := True.intro
theorem safe_lit (s : String) : p.Safe (lit s) := True.intro
theorem safe_fresh_iff (v : FV) : p.Safe (Q (.fresh v)) ↔ ¬ p.protected_ (Q (.fresh v)) := Iff.rfl

theorem safe_pair (a b : C) : p.Safe (cpair a b) ↔ p.Safe a ∧ p.Safe b := by
  unfold Safe; rw [val_app]; rfl

theorem safe_pk (k : C) : p.Safe (cpk k) := by
  unfold Safe; rw [val_app]; trivial

theorem safe_aenc_pk (m sk : C) :
    p.Safe (caenc m (cpk sk)) ↔ p.Safe m ∨ p.allowed sk m := by
  unfold Safe
  rw [val_app, List.map_cons, List.map_cons, List.map_nil, val_app, List.map_cons, List.map_nil]
  change ((p.val m).safe p.allowed ∨ p.allowed (p.val sk).cls (p.val m).cls) ↔ _
  rw [val_cls, val_cls]

theorem op_safe (s : String) (xs : List C) (h : ∀ x ∈ xs, p.Safe x) :
    (p.op (FunctionSymbolName.mk s) (xs.map p.val)).safe p.allowed := by
  have hs : ∀ v ∈ xs.map p.val, v.safe p.allowed := by
    rintro v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
    exact h x hx
  generalize hys : xs.map p.val = ys at hs ⊢
  unfold op
  split
  · rename_i a b _
    exact ⟨hs a (.head _), hs b (.tail _ (.head _))⟩
  · rename_i a _
    have ha : a.safe p.allowed := hs a (.head _)
    cases a with
    | pair l r => exact ha.1
    | atom _ _ | pk _ | aenc _ _ => exact ha
  · rename_i a _
    have ha : a.safe p.allowed := hs a (.head _)
    cases a with
    | pair l r => exact ha.2
    | atom _ _ | pk _ | aenc _ _ => exact ha
  · trivial
  · rename_i m k _
    have hm : m.safe p.allowed := hs m (.head _)
    have hk : k.safe p.allowed := hs k (.tail _ (.head _))
    cases k with
    | pk _ => exact .inl hm
    | atom _ _ | pair _ _ | aenc _ _ => exact ⟨hm, hk⟩
  · rename_i c k _
    have hc : c.safe p.allowed := hs c (.head _)
    have hk : k.safe p.allowed := hs k (.tail _ (.head _))
    cases c with
    | atom _ _ | pair _ _ | pk _ => exact ⟨hc, hk⟩
    | aenc vm vck =>
      cases vck with
      | atom _ _ | pair _ _ | aenc _ _ => exact ⟨hc, hk⟩
      | pk vsk =>
        dsimp only
        by_cases eqk : vsk.cls = k.cls
        · simp only [eqk, ↓reduceIte]
          rcases hc with hm | hal
          · exact hm
          · have hmem : k ∈ xs.map p.val := hys ▸ .tail _ (.head _)
            obtain ⟨xk, hxk, rfl⟩ := List.mem_map.mp hmem
            obtain ⟨v, hv', hprot⟩ := p.allowed_fresh vsk.cls vm.cls hal
            have hx' : xk = Q (.fresh v) := (val_cls p xk).symm.trans (eqk.symm.trans hv')
            exact absurd hprot ((p.safe_fresh_iff v).mp (hx' ▸ h xk hxk))
        · simp only [eqk, ↓reduceIte]
          exact ⟨hc, hk⟩
  · exact hs

theorem safe_apply (f : String) (xs : List C) (h : ∀ x ∈ xs, p.Safe x) : p.Safe (app f xs) := by
  unfold Safe; rw [val_app]; exact p.op_safe f xs h

end Policy

/-! ## Protocol script tails and fresh-value origins -/

def msg1 (I ni : C) : C := cpair (lit "1") (cpair I ni)
def msg2 (R ni nr : C) : C := cpair (lit "2") (cpair R (cpair ni nr))
def msg3 (nr : C) : C := cpair (lit "3") nr

def tailI7 (I R nr : C) : C := cpseq (cpsecret I R nr) cpzero
def tailI6 (I R ni nr : C) : C := cpseq (cpsecret I R ni) (tailI7 I R nr)
def tailI5 (I R ni pkR nr : C) : C := cpseq (cpsend (caenc (msg3 nr) pkR)) (tailI6 I R ni nr)
def tailI4 (I R ni pkR skI nr : C) : C := cpseq (cprecv (caenc (msg2 R ni nr) (cpk skI))) (tailI5 I R ni pkR nr)
def tailI3 (I R ni pkR skI nr : C) : C := cpseq (cpgetSk I skI) (tailI4 I R ni pkR skI nr)
def tailI2 (I R ni pkR skI nr : C) : C := cpseq (cpsend (caenc (msg1 I ni) pkR)) (tailI3 I R ni pkR skI nr)
def tailI1 (I R ni pkR skI nr : C) : C := cpseq (cpgetPk R pkR) (tailI2 I R ni pkR skI nr)
def tailI0 (I R ni pkR skI nr : C) : C := cpseq (cpgen ni) (tailI1 I R ni pkR skI nr)

def tailR7 (I R nr : C) : C := cpseq (cpsecret I R nr) cpzero
def tailR6 (I R ni nr : C) : C := cpseq (cpsecret I R ni) (tailR7 I R nr)
def tailR5 (I R ni nr skR : C) : C := cpseq (cprecv (caenc (msg3 nr) (cpk skR))) (tailR6 I R ni nr)
def tailR4 (I R ni nr pkI skR : C) : C := cpseq (cpsend (caenc (msg2 R ni nr) pkI)) (tailR5 I R ni nr skR)
def tailR3 (I R ni nr pkI skR : C) : C := cpseq (cpgetPk I pkI) (tailR4 I R ni nr pkI skR)
def tailR2 (I R ni nr pkI skR : C) : C := cpseq (cpgen nr) (tailR3 I R ni nr pkI skR)
def tailR1 (I R ni nr pkI skR : C) : C := cpseq (cprecv (caenc (msg1 I ni) (cpk skR))) (tailR2 I R ni nr pkI skR)
def tailR0 (I R ni nr pkI skR : C) : C := cpseq (cpgetSk R skR) (tailR1 I R ni nr pkI skR)

section Execution
variable (ex : Exe)

def Honest (X : C) : Prop := ∀ t, ¬ ex.trace.actionOccursAt (row "LtkRev" [X]) t

def RegKey (X sk : C) : Prop :=
  ∃ i σ, Fire ex i Rules[6] σ ∧ Q (P σ "A") = X ∧ Q (F σ "sk") = sk

def IsInitNonce (I R ni : C) : Prop :=
  ∃ i σ pkR skI nr, Fire ex i Rules[0] σ ∧ Q (V σ "n") = ni ∧
    Q (V σ "rest") = tailI1 I R ni pkR skI nr ∧ ∃ v : FV, ni = Q (.fresh v)

def IsRespNonce (I R ni nr : C) : Prop :=
  ∃ i σ pkI skR, Fire ex i Rules[0] σ ∧ Q (V σ "n") = nr ∧
    Q (V σ "rest") = tailR3 I R ni nr pkI skR ∧ ∃ v : FV, nr = Q (.fresh v)

def Protected (x : C) : Prop :=
  (∃ X, RegKey ex X x ∧ Honest ex X) ∨
  (∃ I R, IsInitNonce ex I R x ∧ Honest ex I ∧ Honest ex R) ∨
  (∃ I R ni, IsRespNonce ex I R ni x ∧ Honest ex I ∧ Honest ex R)

def Allowed (sk m : C) : Prop :=
  ∃ X, RegKey ex X sk ∧ Honest ex X ∧
    ((∃ I ni, m = msg1 I ni ∧ IsInitNonce ex I X ni ∧ Honest ex I) ∨
     (∃ R ni nr, m = msg2 R ni nr ∧ IsRespNonce ex X R ni nr ∧ Honest ex R) ∨
     (∃ I ni nr, m = msg3 nr ∧ IsInitNonce ex I X ni ∧ IsRespNonce ex I X ni nr ∧ Honest ex I))

theorem regKey_fresh {X sk : C} (h : RegKey ex X sk) : ∃ v : FV, sk = Q (.fresh v) := by
  obtain ⟨_, σ, f, _, rfl⟩ := h
  obtain ⟨v, hv⟩ := f.sorted ⟨"sk", .fresh⟩
  exact ⟨v, by unfold F; rw [hv]⟩

theorem protected_fresh {x : C} (h : Protected ex x) : ∃ v : FV, x = Q (.fresh v) := by
  rcases h with ⟨_, hk, _⟩ | ⟨_, _, ⟨_, _, _, _, _, _, _, _, hf⟩, _⟩ | ⟨_, _, _, ⟨_, _, _, _, _, _, _, hf⟩, _⟩
  · exact regKey_fresh ex hk
  · exact hf
  · exact hf

def policy : Policy where
  protected_ := Protected ex
  allowed := Allowed ex
  allowed_fresh := fun sk m ⟨X, hk, hh, _⟩ => by
    obtain ⟨v, hv⟩ := regKey_fresh ex hk
    exact ⟨v, hv, .inl ⟨X, hv ▸ hk, hh⟩⟩

theorem fr_unique {i j : Nat} {r1 r2 : Rule} {σ1 σ2 : GS} {x : C} (ok : Valid ex)
    (f1 : Fire ex i r1 σ1) (f2 : Fire ex j r2 σ2)
    (h1 : row "Fr" [x] ∈ (r1.inst E σ1).premises) (h2 : row "Fr" [x] ∈ (r2.inst E σ2).premises) :
    i = j :=
  ex.fresh_consumers_unique ok noFrConc x f1.within f2.within (f1.same ▸ h1) (f2.same ▸ h2)

theorem regKey_unique (ok : Valid ex) {X X' sk : C} (h1 : RegKey ex X sk) (h2 : RegKey ex X' sk) : X = X' := by
  obtain ⟨i, σ1, f1, rfl, rfl⟩ := h1
  obtain ⟨j, σ2, f2, rfl, eq⟩ := h2
  have hm1 : row "Fr" [Q (F σ1 "sk")] ∈ (Rules[6].inst E σ1).premises := .head _
  have hm2 : row "Fr" [Q (F σ2 "sk")] ∈ (Rules[6].inst E σ2).premises := .head _
  rw [eq] at hm2
  obtain rfl := fr_unique ex ok f1 f2 hm1 hm2
  exact congrArg (fun g : GroundRuleInstance FV PV E => field 0 (g.conclusions.getD 0 (row "" [])))
    (f1.same.symm.trans f2.same)

theorem regKey_ne_pgen (ok : Valid ex) {X sk : C} {i : Nat} {σ : GS}
    (hk : RegKey ex X sk) (fp : Fire ex i Rules[0] σ) (eq : Q (V σ "n") = sk) : False := by
  obtain ⟨j, τ, fr, _, rfl⟩ := hk
  have hm1 : row "Fr" [Q (V σ "n")] ∈ (Rules[0].inst E σ).premises := .tail _ (.head _)
  have hm2 : row "Fr" [Q (F τ "sk")] ∈ (Rules[6].inst E τ).premises := .head _
  rw [eq] at hm1
  obtain rfl := fr_unique ex ok fp fr hm1 hm2
  have hname : "Eval" = "Ltk" :=
    congrArg (fun g : GroundRuleInstance FV PV E => (g.conclusions.getD 0 (row "" [])).name)
      (fp.same.symm.trans fr.same)
  exact absurd hname (by decide)

theorem regKey_ne_freshK (ok : Valid ex) {X sk : C} {i : Nat} {σ : GS}
    (hk : RegKey ex X sk) (fk : Fire ex i freshKRule σ) (eq : Q (F σ "x") = sk) : False := by
  obtain ⟨j, τ, fr, _, rfl⟩ := hk
  have hm1 : row "Fr" [Q (F σ "x")] ∈ (freshKRule.inst E σ).premises := .head _
  have hm2 : row "Fr" [Q (F τ "sk")] ∈ (Rules[6].inst E τ).premises := .head _
  rw [eq] at hm1
  obtain rfl := fr_unique ex ok fk fr hm1 hm2
  have hname : "K" = "Ltk" :=
    congrArg (fun g : GroundRuleInstance FV PV E => (g.conclusions.getD 0 (row "" [])).name)
      (fk.same.symm.trans fr.same)
  exact absurd hname (by decide)

theorem pgen_ne_freshK (ok : Valid ex) {i j : Nat} {σ τ : GS}
    (fp : Fire ex i Rules[0] σ) (fk : Fire ex j freshKRule τ) (eq : Q (F τ "x") = Q (V σ "n")) : False := by
  have hm1 : row "Fr" [Q (F τ "x")] ∈ (freshKRule.inst E τ).premises := .head _
  have hm2 : row "Fr" [Q (V σ "n")] ∈ (Rules[0].inst E σ).premises := .tail _ (.head _)
  rw [eq] at hm1
  obtain rfl := fr_unique ex ok fk fp hm1 hm2
  have hname : "K" = "Eval" :=
    congrArg (fun g : GroundRuleInstance FV PV E => (g.conclusions.getD 0 (row "" [])).name)
      (fk.same.symm.trans fp.same)
  exact absurd hname (by decide)

theorem pgen_same_rest (ok : Valid ex) {i j : Nat} {σ τ : GS}
    (f1 : Fire ex i Rules[0] σ) (f2 : Fire ex j Rules[0] τ) (eq : Q (V σ "n") = Q (V τ "n")) :
    Q (V σ "rest") = Q (V τ "rest") := by
  have hm1 : row "Fr" [Q (V σ "n")] ∈ (Rules[0].inst E σ).premises := .tail _ (.head _)
  have hm2 : row "Fr" [Q (V τ "n")] ∈ (Rules[0].inst E τ).premises := .tail _ (.head _)
  rw [eq] at hm1
  obtain rfl := fr_unique ex ok f1 f2 hm1 hm2
  exact congrArg (fun g : GroundRuleInstance FV PV E => field 0 (g.conclusions.getD 0 (row "" [])))
    (f1.same.symm.trans f2.same)

theorem tailI1_ne_tailR3 {I R ni pkR skI nr I' R' ni' nr' pkI skR : C}
    (h : tailI1 I R ni pkR skI nr = tailR3 I' R' ni' nr' pkI skR) : False := by
  dsimp only [tailI1, tailI2, tailR3, tailR4, msg1, msg2] at h
  have h2 := (pseq_inj (pseq_inj h).2).1
  have ha := (aenc_inj (psend_inj h2)).1
  exact lit_ne (by decide) (pair_inj ha).1

theorem initNonce_unique (ok : Valid ex) {I R I' R' ni : C}
    (h1 : IsInitNonce ex I R ni) (h2 : IsInitNonce ex I' R' ni) : I = I' ∧ R = R' := by
  obtain ⟨_, _, _, _, _, f1, e1, r1, _⟩ := h1
  obtain ⟨_, _, _, _, _, f2, e2, r2, _⟩ := h2
  have eq := r1.symm.trans ((pgen_same_rest ex ok f1 f2 (e1.trans e2.symm)).trans r2)
  dsimp only [tailI1, tailI2, msg1] at eq
  have hR := (pgetPk_inj (pseq_inj eq).1).1
  have hm := (aenc_inj (psend_inj (pseq_inj (pseq_inj eq).2).1)).1
  have hI := (pair_inj (pair_inj hm).2).1
  exact ⟨hI, hR⟩

theorem respNonce_unique (ok : Valid ex) {I R ni I' R' ni' nr : C}
    (h1 : IsRespNonce ex I R ni nr) (h2 : IsRespNonce ex I' R' ni' nr) :
    I = I' ∧ R = R' ∧ ni = ni' := by
  obtain ⟨_, _, _, _, f1, e1, r1, _⟩ := h1
  obtain ⟨_, _, _, _, f2, e2, r2, _⟩ := h2
  have eq := r1.symm.trans ((pgen_same_rest ex ok f1 f2 (e1.trans e2.symm)).trans r2)
  dsimp only [tailR3, tailR4, msg2] at eq
  have hI := (pgetPk_inj (pseq_inj eq).1).1
  have hm := (aenc_inj (psend_inj (pseq_inj (pseq_inj eq).2).1)).1
  have hp := pair_inj (pair_inj hm).2
  exact ⟨hI, hp.1, (pair_inj hp.2).1⟩

theorem init_ne_resp (ok : Valid ex) {I R I' R' ni x : C}
    (h1 : IsInitNonce ex I R x) (h2 : IsRespNonce ex I' R' ni x) : False := by
  obtain ⟨_, _, _, _, _, f1, e1, r1, _⟩ := h1
  obtain ⟨_, _, _, _, f2, e2, r2, _⟩ := h2
  exact tailI1_ne_tailR3 (r1.symm.trans ((pgen_same_rest ex ok f1 f2 (e1.trans e2.symm)).trans r2))

theorem safe_of_unprotected_init (ok : Valid ex) {I R ni : C}
    (hi : IsInitNonce ex I R ni) (hn : ¬ (Honest ex I ∧ Honest ex R)) : (policy ex).Safe ni := by
  have hi0 := hi
  obtain ⟨_, _, _, _, _, fp, heq, _, v, hv⟩ := hi0
  rw [hv, (policy ex).safe_fresh_iff]
  rintro (⟨X, hk, _⟩ | ⟨I', R', hi', hI', hR'⟩ | ⟨I', R', ni', hr', _, _⟩)
  · exact regKey_ne_pgen ex ok hk fp (heq.trans hv)
  · obtain ⟨hI, hR⟩ := initNonce_unique ex ok (hv ▸ hi) hi'
    exact hn ⟨hI ▸ hI', hR ▸ hR'⟩
  · exact init_ne_resp ex ok (hv ▸ hi) hr'

theorem safe_of_unprotected_resp (ok : Valid ex) {I R ni nr : C}
    (hr : IsRespNonce ex I R ni nr) (hn : ¬ (Honest ex I ∧ Honest ex R)) : (policy ex).Safe nr := by
  have hr0 := hr
  obtain ⟨_, _, _, _, fp, heq, _, v, hv⟩ := hr0
  rw [hv, (policy ex).safe_fresh_iff]
  rintro (⟨X, hk, _⟩ | ⟨I', R', hi', _, _⟩ | ⟨I', R', ni', hr', hI', hR'⟩)
  · exact regKey_ne_pgen ex ok hk fp (heq.trans hv)
  · exact init_ne_resp ex ok hi' (hv ▸ hr)
  · obtain ⟨hI, hR, _⟩ := respNonce_unique ex ok (hv ▸ hr) hr'
    exact hn ⟨hI ▸ hI', hR ▸ hR'⟩

theorem not_safe_of_protected {x : C} (hp : Protected ex x) : ¬ (policy ex).Safe x := by
  obtain ⟨v, hv⟩ := protected_fresh ex hp
  rw [hv, (policy ex).safe_fresh_iff]
  exact fun h => h (hv ▸ hp)

theorem allowed_m1 (ok : Valid ex) {X sk I ni : C} (hk : RegKey ex X sk)
    (hal : Allowed ex sk (msg1 I ni)) : Honest ex X ∧ Honest ex I ∧ IsInitNonce ex I X ni := by
  obtain ⟨X', hk', hX', h1 | h2 | h3⟩ := hal
  · obtain rfl := regKey_unique ex ok hk hk'
    obtain ⟨I', ni', eq, hi, hI'⟩ := h1
    dsimp only [msg1] at eq
    obtain ⟨rfl, rfl⟩ := pair_inj (pair_inj eq).2
    exact ⟨hX', hI', hi⟩
  · obtain ⟨_, _, _, eq, _⟩ := h2
    dsimp only [msg1, msg2] at eq
    exact (lit_ne (by decide) (pair_inj eq).1).elim
  · obtain ⟨_, _, _, eq, _⟩ := h3
    dsimp only [msg1, msg3] at eq
    exact (lit_ne (by decide) (pair_inj eq).1).elim

theorem allowed_m2 (ok : Valid ex) {X sk R ni nr : C} (hk : RegKey ex X sk)
    (hal : Allowed ex sk (msg2 R ni nr)) : Honest ex X ∧ Honest ex R ∧ IsRespNonce ex X R ni nr := by
  obtain ⟨X', hk', hX', h1 | h2 | h3⟩ := hal
  · obtain ⟨_, _, eq, _⟩ := h1
    dsimp only [msg1, msg2] at eq
    exact (lit_ne (by decide) (pair_inj eq).1).elim
  · obtain rfl := regKey_unique ex ok hk hk'
    obtain ⟨R', ni', nr', eq, hr, hR'⟩ := h2
    dsimp only [msg2] at eq
    have hp := pair_inj (pair_inj eq).2
    obtain ⟨rfl, rfl⟩ := pair_inj hp.2
    obtain rfl := hp.1
    exact ⟨hX', hR', hr⟩
  · obtain ⟨_, _, _, eq, _⟩ := h3
    dsimp only [msg2, msg3] at eq
    exact (lit_ne (by decide) (pair_inj eq).1).elim

theorem allowed_m3 (ok : Valid ex) {X sk nr : C} (hk : RegKey ex X sk)
    (hal : Allowed ex sk (msg3 nr)) :
    ∃ I ni, Honest ex X ∧ Honest ex I ∧ IsInitNonce ex I X ni ∧ IsRespNonce ex I X ni nr := by
  obtain ⟨X', hk', hX', h1 | h2 | h3⟩ := hal
  · obtain ⟨_, _, eq, _⟩ := h1
    dsimp only [msg1, msg3] at eq
    exact (lit_ne (by decide) (pair_inj eq).1).elim
  · obtain ⟨_, _, _, eq, _⟩ := h2
    dsimp only [msg2, msg3] at eq
    exact (lit_ne (by decide) (pair_inj eq).1).elim
  · obtain rfl := regKey_unique ex ok hk hk'
    obtain ⟨I, ni, nr', eq, hi, hr, hI⟩ := h3
    dsimp only [msg3] at eq
    obtain rfl := (pair_inj eq).2
    exact ⟨I, ni, hX', hI, hi, hr⟩

/-! ## Fact and action invariant across the 10 protocol rules and message deduction -/

def EvalInv (e : C) : Prop :=
  (∃ I R ni pkR skI nr, e = tailI0 I R ni pkR skI nr ∧ (policy ex).Safe I) ∨
  (∃ I R ni pkR skI nr, e = tailI1 I R ni pkR skI nr ∧ (policy ex).Safe I ∧ IsInitNonce ex I R ni) ∨
  (∃ I R ni pkR skI nr skR, e = tailI2 I R ni pkR skI nr ∧ (policy ex).Safe I ∧ IsInitNonce ex I R ni ∧
    pkR = cpk skR ∧ RegKey ex R skR) ∨
  (∃ I R ni pkR skI nr skR, e = tailI3 I R ni pkR skI nr ∧ IsInitNonce ex I R ni ∧
    pkR = cpk skR ∧ RegKey ex R skR) ∨
  (∃ I R ni pkR skI nr skR, e = tailI4 I R ni pkR skI nr ∧ IsInitNonce ex I R ni ∧
    pkR = cpk skR ∧ RegKey ex R skR ∧ RegKey ex I skI) ∨
  (∃ I R ni pkR nr skR, e = tailI5 I R ni pkR nr ∧ IsInitNonce ex I R ni ∧
    pkR = cpk skR ∧ RegKey ex R skR ∧
    (Honest ex I ∧ Honest ex R → IsRespNonce ex I R ni nr) ∧
    (¬ (Honest ex I ∧ Honest ex R) → (policy ex).Safe nr)) ∨
  (∃ I R ni nr, e = tailI6 I R ni nr ∧ IsInitNonce ex I R ni ∧
    (Honest ex I ∧ Honest ex R → IsRespNonce ex I R ni nr)) ∨
  (∃ I R ni nr, e = tailI7 I R nr ∧
    (Honest ex I ∧ Honest ex R → IsRespNonce ex I R ni nr)) ∨
  (∃ I R ni nr pkI skR, e = tailR0 I R ni nr pkI skR ∧ (policy ex).Safe R) ∨
  (∃ I R ni nr pkI skR, e = tailR1 I R ni nr pkI skR ∧ (policy ex).Safe R ∧ RegKey ex R skR) ∨
  (∃ I R ni nr pkI skR, e = tailR2 I R ni nr pkI skR ∧ (policy ex).Safe R ∧ RegKey ex R skR ∧
    (¬ (Honest ex I ∧ Honest ex R) → (policy ex).Safe ni)) ∨
  (∃ I R ni nr pkI skR, e = tailR3 I R ni nr pkI skR ∧ (policy ex).Safe R ∧ RegKey ex R skR ∧
    IsRespNonce ex I R ni nr ∧ (¬ (Honest ex I ∧ Honest ex R) → (policy ex).Safe ni)) ∨
  (∃ I R ni nr pkI skR skI, e = tailR4 I R ni nr pkI skR ∧ (policy ex).Safe R ∧ RegKey ex R skR ∧
    IsRespNonce ex I R ni nr ∧ pkI = cpk skI ∧ RegKey ex I skI ∧
    (¬ (Honest ex I ∧ Honest ex R) → (policy ex).Safe ni)) ∨
  (∃ I R ni nr skR, e = tailR5 I R ni nr skR ∧ RegKey ex R skR ∧ IsRespNonce ex I R ni nr) ∨
  (∃ I R ni nr, e = tailR6 I R ni nr ∧ IsRespNonce ex I R ni nr ∧
    (Honest ex I ∧ Honest ex R → IsInitNonce ex I R ni)) ∨
  (∃ I R ni nr, e = tailR7 I R nr ∧ IsRespNonce ex I R ni nr) ∨
  (e = cpzero)

abbrev Holds (f : GFact FV PV E) : Prop :=
  match f.name with
  | "In" | "K" | "Out" => (policy ex).Safe (field 0 f)
  | "Fr" => ∃ v : FV, field 0 f = Q (.fresh v)
  | "Ltk" => RegKey ex (field 0 f) (field 1 f)
  | "Pk" => ∃ sk, field 1 f = cpk sk ∧ RegKey ex (field 0 f) sk
  | "Eval" => EvalInv ex (field 0 f)
  | "Secret" => Honest ex (field 0 f) ∧ Honest ex (field 1 f) → Protected ex (field 2 f)
  | _ => True

theorem rule_mem_cases : ∀ r ∈ Rules ++ [freshRule],
    r = Rules[0] ∨ r = Rules[1] ∨ r = Rules[2] ∨ r = Rules[3] ∨ r = Rules[4] ∨
    r = Rules[5] ∨ r = Rules[6] ∨ r = Rules[7] ∨ r = Rules[8] ∨ r = Rules[9] ∨
    r = outRule ∨ r = inRule ∨ r = freshKRule ∨ r = pubKRule ∨
    (∃ f ∈ deep.sig.funs, r = appKRule f) ∨ r = freshRule := by
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · change r ∈ [Rules[0], Rules[1], Rules[2], Rules[3], Rules[4], Rules[5], Rules[6], Rules[7], Rules[8], Rules[9]] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr (.inl rfl)))
      · exact .inr (.inr (.inr (.inr (.inl rfl))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
    · unfold messageDeductionRules at hr
      have hd : destKRules deep.sig = [] := by decide +kernel
      have hm : deep.sig.multiset = false := by decide +kernel
      have ha : deep.sig.ac = [] := by decide +kernel
      have hn : deep.sig.nat = false := by decide +kernel
      simp only [hd, hm, ha, hn, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.map_nil,
        List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map, List.mem_filter] at hr
      rcases hr with (rfl | rfl | rfl | rfl) | ⟨f, ⟨hf, _⟩, rfl⟩
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨f, hf, rfl⟩))))))))))))))
  · obtain rfl := List.mem_singleton.mp hr
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))))))

theorem step_holds (ok : Valid ex) {i : Nat} {r : Rule} {σ : GS}
    (fire : Fire ex i r σ) (mem : r ∈ Rules ++ [freshRule])
    (ih : ∀ p ∈ r.premises, Holds ex (p.inst E σ)) :
    ∀ q ∈ r.conclusions ++ r.actions, Holds ex (q.inst E σ) := by
  intro q hq
  rcases rule_mem_cases r mem with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | ⟨f, _, rfl⟩ | rfl
  · -- Rules[0]: Eval_pgen
    obtain rfl := List.mem_singleton.mp hq
    have hev : EvalInv ex (Q (.app (FunctionSymbolName.mk "pseq") [.app (FunctionSymbolName.mk "pgen") [V σ "n"], V σ "rest"])) :=
      ih Rules[0].premises[0] (.head _)
    simp only [Q_app, List.map_cons, List.map_nil] at hev
    have hfr : ∃ v : FV, Q (V σ "n") = Q (.fresh v) :=
      ih Rules[0].premises[1] (.tail _ (.head _))
    rcases hev with
      ⟨I, R, ni, pkR, skI, nr, eq, hI⟩ | ⟨_, _, _, _, _, _, eq, _⟩ |
      ⟨_, _, _, _, _, _, _, eq, _⟩ | ⟨_, _, _, _, _, _, _, eq, _⟩ |
      ⟨_, _, _, _, _, _, _, eq, _⟩ | ⟨_, _, _, _, _, _, eq, _⟩ |
      ⟨_, _, _, _, eq, _⟩ | ⟨_, _, _, _, eq, _⟩ |
      ⟨_, _, _, _, _, _, eq, _⟩ | ⟨_, _, _, _, _, _, eq, _⟩ |
      ⟨I, R, ni, nr, pkI, skR, eq, hR, hkR, hni⟩ | ⟨_, _, _, _, _, _, eq, _⟩ |
      ⟨_, _, _, _, _, _, _, eq, _⟩ | ⟨_, _, _, _, _, eq, _⟩ |
      ⟨_, _, _, _, eq, _⟩ | ⟨_, _, _, _, eq, _⟩ | eq
    · dsimp only [tailI0] at eq
      obtain ⟨hn, hr⟩ := pseq_inj eq
      have hni := pgen_inj hn
      subst hni
      exact .inr (.inl ⟨I, R, Q (V σ "n"), pkR, skI, nr, hr, hI, i, σ, pkR, skI, nr, fire, rfl, hr, hfr⟩)
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · dsimp only [tailR2] at eq
      obtain ⟨hn, hr⟩ := pseq_inj eq
      have hnr := pgen_inj hn
      subst hnr
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
        ⟨I, R, ni, Q (V σ "n"), pkI, skR, hr, hR, hkR,
          ⟨i, σ, pkI, skR, fire, rfl, hr, hfr⟩, hni⟩)))))))))))
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (app_free_ne (by decide) (by decide) (by decide) eq).elim
  · -- Rules[1]: Eval_psend
    have hev : EvalInv ex (Q (.app (FunctionSymbolName.mk "pseq") [.app (FunctionSymbolName.mk "psend") [V σ "m"], V σ "rest"])) :=
      ih Rules[1].premises[0] (.head _)
    simp only [Q_app, List.map_cons, List.map_nil] at hev
    change q ∈ [Rules[1].conclusions[0], Rules[1].conclusions[1]] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hev with
      ⟨_, _, _, _, _, _, eq, _⟩ | ⟨_, _, _, _, _, _, eq, _⟩ |
      ⟨I, R, ni, pkR, skI, nr, skR, eq, hI, hi, hpkR, hkR⟩ | ⟨_, _, _, _, _, _, _, eq, _⟩ |
      ⟨_, _, _, _, _, _, _, eq, _⟩ | ⟨I, R, ni, pkR, nr, skR, eq, hi, hpkR, hkR, hresp, hnr⟩ |
      ⟨_, _, _, _, eq, _⟩ | ⟨_, _, _, _, eq, _⟩ |
      ⟨_, _, _, _, _, _, eq, _⟩ | ⟨_, _, _, _, _, _, eq, _⟩ |
      ⟨_, _, _, _, _, _, eq, _⟩ | ⟨_, _, _, _, _, _, eq, _⟩ |
      ⟨I, R, ni, nr, pkI, skR, skI, eq, hR, hkR, hresp, hpkI, hkI, hni⟩ | ⟨_, _, _, _, _, eq, _⟩ |
      ⟨_, _, _, _, eq, _⟩ | ⟨_, _, _, _, eq, _⟩ | eq
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · dsimp only [tailI2] at eq
      obtain ⟨hm, hr⟩ := pseq_inj eq
      have hm' : Q (V σ "m") = caenc (msg1 I ni) pkR := psend_inj hm
      rcases hq with rfl | rfl
      · exact .inr (.inr (.inr (.inl ⟨I, R, ni, pkR, skI, nr, skR, hr, hi, hpkR, hkR⟩)))
      · change (policy ex).Safe (Q (V σ "m"))
        rw [hm', hpkR, (policy ex).safe_aenc_pk]
        by_cases hh : Honest ex I ∧ Honest ex R
        · exact .inr ⟨R, hkR, hh.2, .inl ⟨I, ni, rfl, hi, hh.1⟩⟩
        · left
          rw [msg1, (policy ex).safe_pair, (policy ex).safe_pair]
          exact ⟨(policy ex).safe_lit _, hI, safe_of_unprotected_init ex ok hi hh⟩
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · dsimp only [tailI5] at eq
      obtain ⟨hm, hr⟩ := pseq_inj eq
      have hm' : Q (V σ "m") = caenc (msg3 nr) pkR := psend_inj hm
      rcases hq with rfl | rfl
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨I, R, ni, nr, hr, hi, hresp⟩))))))
      · change (policy ex).Safe (Q (V σ "m"))
        rw [hm', hpkR, (policy ex).safe_aenc_pk]
        by_cases hh : Honest ex I ∧ Honest ex R
        · exact .inr ⟨R, hkR, hh.2, .inr (.inr ⟨I, ni, nr, rfl, hi, hresp hh, hh.1⟩)⟩
        · left
          rw [msg3, (policy ex).safe_pair]
          exact ⟨(policy ex).safe_lit _, hnr hh⟩
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · dsimp only [tailR4] at eq
      obtain ⟨hm, hr⟩ := pseq_inj eq
      have hm' : Q (V σ "m") = caenc (msg2 R ni nr) pkI := psend_inj hm
      rcases hq with rfl | rfl
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
          ⟨I, R, ni, nr, skR, hr, hkR, hresp⟩)))))))))))))
      · change (policy ex).Safe (Q (V σ "m"))
        rw [hm', hpkI, (policy ex).safe_aenc_pk]
        by_cases hh : Honest ex I ∧ Honest ex R
        · exact .inr ⟨I, hkI, hh.1, .inr (.inl ⟨R, ni, nr, rfl, hresp, hh.2⟩)⟩
        · left
          rw [msg2, (policy ex).safe_pair, (policy ex).safe_pair, (policy ex).safe_pair]
          exact ⟨(policy ex).safe_lit _, hR, hni hh, safe_of_unprotected_resp ex ok hresp hh⟩
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (app_free_ne (by decide) (by decide) (by decide) eq).elim
  · -- Rules[2]: Eval_precv
    obtain rfl := List.mem_singleton.mp hq
    have hev : EvalInv ex (Q (.app (FunctionSymbolName.mk "pseq") [.app (FunctionSymbolName.mk "precv") [V σ "m"], V σ "rest"])) :=
      ih Rules[2].premises[0] (.head _)
    simp only [Q_app, List.map_cons, List.map_nil] at hev
    have hin : (policy ex).Safe (Q (V σ "m")) :=
      ih Rules[2].premises[1] (.tail _ (.head _))
    rcases hev with
      ⟨_, _, _, _, _, _, eq, _⟩ | ⟨_, _, _, _, _, _, eq, _⟩ |
      ⟨_, _, _, _, _, _, _, eq, _⟩ | ⟨_, _, _, _, _, _, _, eq, _⟩ |
      ⟨I, R, ni, pkR, skI, nr, skR, eq, hi, hpkR, hkR, hkI⟩ | ⟨_, _, _, _, _, _, eq, _⟩ |
      ⟨_, _, _, _, eq, _⟩ | ⟨_, _, _, _, eq, _⟩ |
      ⟨_, _, _, _, _, _, eq, _⟩ | ⟨I, R, ni, nr, pkI, skR, eq, hR, hkR⟩ |
      ⟨_, _, _, _, _, _, eq, _⟩ | ⟨_, _, _, _, _, _, eq, _⟩ |
      ⟨_, _, _, _, _, _, _, eq, _⟩ | ⟨I, R, ni, nr, skR, eq, hkR, hresp⟩ |
      ⟨_, _, _, _, eq, _⟩ | ⟨_, _, _, _, eq, _⟩ | eq
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · dsimp only [tailI4] at eq
      obtain ⟨hm, hr⟩ := pseq_inj eq
      have hm' : Q (V σ "m") = caenc (msg2 R ni nr) (cpk skI) := precv_inj hm
      rw [hm', (policy ex).safe_aenc_pk] at hin
      refine .inr (.inr (.inr (.inr (.inr (.inl ⟨I, R, ni, pkR, nr, skR, hr, hi, hpkR, hkR, ?_, ?_⟩)))))
      · intro hh
        rcases hin with hsafe | hal
        · rw [msg2, (policy ex).safe_pair, (policy ex).safe_pair, (policy ex).safe_pair] at hsafe
          exact (not_safe_of_protected ex (.inr (.inl ⟨I, R, hi, hh.1, hh.2⟩)) hsafe.2.2.1).elim
        · exact (allowed_m2 ex ok hkI hal).2.2
      · intro hnh
        rcases hin with hsafe | hal
        · rw [msg2, (policy ex).safe_pair, (policy ex).safe_pair, (policy ex).safe_pair] at hsafe
          exact hsafe.2.2.2
        · obtain ⟨hI, hR, _⟩ := allowed_m2 ex ok hkI hal
          exact (hnh ⟨hI, hR⟩).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · dsimp only [tailR1] at eq
      obtain ⟨hm, hr⟩ := pseq_inj eq
      have hm' : Q (V σ "m") = caenc (msg1 I ni) (cpk skR) := precv_inj hm
      rw [hm', (policy ex).safe_aenc_pk] at hin
      refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
        ⟨I, R, ni, nr, pkI, skR, hr, hR, hkR, ?_⟩))))))))))
      intro hnh
      rcases hin with hsafe | hal
      · rw [msg1, (policy ex).safe_pair, (policy ex).safe_pair] at hsafe
        exact hsafe.2.2
      · obtain ⟨hR', hI', _⟩ := allowed_m1 ex ok hkR hal
        exact (hnh ⟨hI', hR'⟩).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · dsimp only [tailR5] at eq
      obtain ⟨hm, hr⟩ := pseq_inj eq
      have hm' : Q (V σ "m") = caenc (msg3 nr) (cpk skR) := precv_inj hm
      rw [hm', (policy ex).safe_aenc_pk] at hin
      refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
        ⟨I, R, ni, nr, hr, hresp, ?_⟩))))))))))))))
      intro hh
      rcases hin with hsafe | hal
      · rw [msg3, (policy ex).safe_pair] at hsafe
        exact (not_safe_of_protected ex (.inr (.inr ⟨I, R, ni, hresp, hh.1, hh.2⟩)) hsafe.2).elim
      · obtain ⟨I', ni', _, _, hi', hresp'⟩ := allowed_m3 ex ok hkR hal
        obtain ⟨rfl, _, rfl⟩ := respNonce_unique ex ok hresp hresp'
        exact hi'
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (app_free_ne (by decide) (by decide) (by decide) eq).elim
  · -- Rules[3]: Eval_psecret
    have hev : EvalInv ex (Q (.app (FunctionSymbolName.mk "pseq") [.app (FunctionSymbolName.mk "psecret") [V σ "A", V σ "B", V σ "s"], V σ "rest"])) :=
      ih Rules[3].premises[0] (.head _)
    simp only [Q_app, List.map_cons, List.map_nil] at hev
    change q ∈ [Rules[3].conclusions[0], Rules[3].actions[0]] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hev with
      ⟨_, _, _, _, _, _, eq, _⟩ | ⟨_, _, _, _, _, _, eq, _⟩ |
      ⟨_, _, _, _, _, _, _, eq, _⟩ | ⟨_, _, _, _, _, _, _, eq, _⟩ |
      ⟨_, _, _, _, _, _, _, eq, _⟩ | ⟨_, _, _, _, _, _, eq, _⟩ |
      ⟨I, R, ni, nr, eq, hi, hresp⟩ | ⟨I, R, ni, nr, eq, hresp⟩ |
      ⟨_, _, _, _, _, _, eq, _⟩ | ⟨_, _, _, _, _, _, eq, _⟩ |
      ⟨_, _, _, _, _, _, eq, _⟩ | ⟨_, _, _, _, _, _, eq, _⟩ |
      ⟨_, _, _, _, _, _, _, eq, _⟩ | ⟨_, _, _, _, _, eq, _⟩ |
      ⟨I, R, ni, nr, eq, hresp, hinit⟩ | ⟨I, R, ni, nr, eq, hresp⟩ | eq
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · dsimp only [tailI6] at eq
      obtain ⟨hs, hr⟩ := pseq_inj eq
      obtain ⟨hA, hB, hS⟩ := psecret_inj hs
      rcases hq with rfl | rfl
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨I, R, ni, nr, hr, hresp⟩)))))))
      · intro hh
        change Protected ex (Q (V σ "s"))
        rw [hS]; exact .inr (.inl ⟨I, R, hi, hA ▸ hh.1, hB ▸ hh.2⟩)
    · dsimp only [tailI7] at eq
      obtain ⟨hs, hr⟩ := pseq_inj eq
      obtain ⟨hA, hB, hS⟩ := psecret_inj hs
      rcases hq with rfl | rfl
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hr)))))))))))))))
      · intro hh
        change Protected ex (Q (V σ "s"))
        rw [hS]; exact .inr (.inr ⟨I, R, ni, hresp ⟨hA ▸ hh.1, hB ▸ hh.2⟩, hA ▸ hh.1, hB ▸ hh.2⟩)
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · dsimp only [tailR6] at eq
      obtain ⟨hs, hr⟩ := pseq_inj eq
      obtain ⟨hA, hB, hS⟩ := psecret_inj hs
      rcases hq with rfl | rfl
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
          ⟨I, R, ni, nr, hr, hresp⟩)))))))))))))))
      · intro hh
        change Protected ex (Q (V σ "s"))
        rw [hS]; exact .inr (.inl ⟨I, R, hinit ⟨hA ▸ hh.1, hB ▸ hh.2⟩, hA ▸ hh.1, hB ▸ hh.2⟩)
    · dsimp only [tailR7] at eq
      obtain ⟨hs, hr⟩ := pseq_inj eq
      obtain ⟨hA, hB, hS⟩ := psecret_inj hs
      rcases hq with rfl | rfl
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hr)))))))))))))))
      · intro hh
        change Protected ex (Q (V σ "s"))
        rw [hS]; exact .inr (.inr ⟨I, R, ni, hresp, hA ▸ hh.1, hB ▸ hh.2⟩)
    · exact (app_free_ne (by decide) (by decide) (by decide) eq).elim
  · -- Rules[4]: Eval_pgetPk
    obtain rfl := List.mem_singleton.mp hq
    have hev : EvalInv ex (Q (.app (FunctionSymbolName.mk "pseq") [.app (FunctionSymbolName.mk "pgetPk") [V σ "A", V σ "pkA"], V σ "rest"])) :=
      ih Rules[4].premises[0] (.head _)
    simp only [Q_app, List.map_cons, List.map_nil] at hev
    have hpk : ∃ sk, Q (V σ "pkA") = cpk sk ∧ RegKey ex (Q (V σ "A")) sk :=
      ih Rules[4].premises[1] (.tail _ (.head _))
    rcases hev with
      ⟨_, _, _, _, _, _, eq, _⟩ | ⟨I, R, ni, pkR, skI, nr, eq, hI, hi⟩ |
      ⟨_, _, _, _, _, _, _, eq, _⟩ | ⟨_, _, _, _, _, _, _, eq, _⟩ |
      ⟨_, _, _, _, _, _, _, eq, _⟩ | ⟨_, _, _, _, _, _, eq, _⟩ |
      ⟨_, _, _, _, eq, _⟩ | ⟨_, _, _, _, eq, _⟩ |
      ⟨_, _, _, _, _, _, eq, _⟩ | ⟨_, _, _, _, _, _, eq, _⟩ |
      ⟨_, _, _, _, _, _, eq, _⟩ | ⟨I, R, ni, nr, pkI, skR, eq, hR, hkR, hresp, hni⟩ |
      ⟨_, _, _, _, _, _, _, eq, _⟩ | ⟨_, _, _, _, _, eq, _⟩ |
      ⟨_, _, _, _, eq, _⟩ | ⟨_, _, _, _, eq, _⟩ | eq
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · dsimp only [tailI1] at eq
      obtain ⟨hg, hr⟩ := pseq_inj eq
      obtain ⟨hA, hp⟩ := pgetPk_inj hg
      obtain ⟨skR, hskR, hkR⟩ := hpk
      exact .inr (.inr (.inl ⟨I, R, ni, pkR, skI, nr, skR, hr, hI, hi, hp ▸ hskR, hA ▸ hkR⟩))
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · dsimp only [tailR3] at eq
      obtain ⟨hg, hr⟩ := pseq_inj eq
      obtain ⟨hA, hp⟩ := pgetPk_inj hg
      obtain ⟨skI, hskI, hkI⟩ := hpk
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
        ⟨I, R, ni, nr, pkI, skR, skI, hr, hR, hkR, hresp, hp ▸ hskI, hA ▸ hkI, hni⟩))))))))))))
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (app_free_ne (by decide) (by decide) (by decide) eq).elim
  · -- Rules[5]: Eval_pgetSk
    obtain rfl := List.mem_singleton.mp hq
    have hev : EvalInv ex (Q (.app (FunctionSymbolName.mk "pseq") [.app (FunctionSymbolName.mk "pgetSk") [V σ "A", V σ "skA"], V σ "rest"])) :=
      ih Rules[5].premises[0] (.head _)
    simp only [Q_app, List.map_cons, List.map_nil] at hev
    have hsk : RegKey ex (Q (V σ "A")) (Q (V σ "skA")) :=
      ih Rules[5].premises[1] (.tail _ (.head _))
    rcases hev with
      ⟨_, _, _, _, _, _, eq, _⟩ | ⟨_, _, _, _, _, _, eq, _⟩ |
      ⟨_, _, _, _, _, _, _, eq, _⟩ | ⟨I, R, ni, pkR, skI, nr, skR, eq, hi, hpkR, hkR⟩ |
      ⟨_, _, _, _, _, _, _, eq, _⟩ | ⟨_, _, _, _, _, _, eq, _⟩ |
      ⟨_, _, _, _, eq, _⟩ | ⟨_, _, _, _, eq, _⟩ |
      ⟨I, R, ni, nr, pkI, skR, eq, hR⟩ | ⟨_, _, _, _, _, _, eq, _⟩ |
      ⟨_, _, _, _, _, _, eq, _⟩ | ⟨_, _, _, _, _, _, eq, _⟩ |
      ⟨_, _, _, _, _, _, _, eq, _⟩ | ⟨_, _, _, _, _, eq, _⟩ |
      ⟨_, _, _, _, eq, _⟩ | ⟨_, _, _, _, eq, _⟩ | eq
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · dsimp only [tailI3] at eq
      obtain ⟨hg, hr⟩ := pseq_inj eq
      obtain ⟨hA, hs⟩ := pgetSk_inj hg
      exact .inr (.inr (.inr (.inr (.inl ⟨I, R, ni, pkR, skI, nr, skR, hr, hi, hpkR, hkR, hA ▸ hs ▸ hsk⟩))))
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · dsimp only [tailR0] at eq
      obtain ⟨hg, hr⟩ := pseq_inj eq
      obtain ⟨hA, hs⟩ := pgetSk_inj hg
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
        ⟨I, R, ni, nr, pkI, skR, hr, hR, hA ▸ hs ▸ hsk⟩)))))))))
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (ne_head (by decide) (by decide) (by decide) eq).elim
    · exact (app_free_ne (by decide) (by decide) (by decide) eq).elim
  · -- Rules[6]: Register_Key
    change q ∈ [Rules[6].conclusions[0], Rules[6].conclusions[1], Rules[6].conclusions[2]] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨i, σ, fire, rfl, rfl⟩
    · refine ⟨Q (F σ "sk"), ?_, i, σ, fire, rfl, rfl⟩
      exact Q_app (FunctionSymbolName.mk "pk") [F σ "sk"]
    · change (policy ex).Safe (Q (.app (FunctionSymbolName.mk "pk") [F σ "sk"]))
      rw [Q_app]; exact (policy ex).safe_pk _
  · -- Rules[7]: Reveal_Ltk
    change q ∈ [Rules[7].conclusions[0], Rules[7].actions[0]] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · have hk : RegKey ex (Q (V σ "A")) (Q (V σ "sk")) := ih Rules[7].premises[0] (.head _)
      obtain ⟨v, hv⟩ := regKey_fresh ex hk
      change (policy ex).Safe (Q (V σ "sk"))
      rw [hv, (policy ex).safe_fresh_iff]
      rintro (⟨X, hk', hX⟩ | ⟨_, _, ⟨_, _, _, _, _, fp, e, _, _⟩, _⟩ | ⟨_, _, _, ⟨_, _, _, _, fp, e, _, _⟩, _⟩)
      · obtain rfl := regKey_unique ex ok (hv ▸ hk) hk'
        exact hX ((i + 1 : Nat) : Rat) ((fire.firingAt ok).action _ (.head _))
      · exact regKey_ne_pgen ex ok (hv ▸ hk) fp e
      · exact regKey_ne_pgen ex ok (hv ▸ hk) fp e
    · trivial
  · -- Rules[8]: Role_I
    obtain rfl := List.mem_singleton.mp hq
    obtain ⟨cI, hcI⟩ := fire.sorted ⟨"I", .pub⟩
    refine .inl ⟨Q (P σ "I"), Q (P σ "R"), Q (V σ "ni"), Q (V σ "pkR"), Q (V σ "skI"), Q (F σ "nr"), ?_, ?_⟩
    · simp only [field, Fact.inst, Term.inst, Term.subst, Term.substList, List.map_cons, List.map_nil,
        List.getElem?_cons_zero, Option.getD_some, Msg.cls_app, tailI0, tailI1, tailI2, tailI3,
        tailI4, tailI5, tailI6, tailI7, msg1, msg2, msg3, lit]
      rfl
    · unfold P; rw [hcI]; exact (policy ex).safe_pub cI
  · -- Rules[9]: Role_R
    obtain rfl := List.mem_singleton.mp hq
    obtain ⟨cR, hcR⟩ := fire.sorted ⟨"R", .pub⟩
    refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨Q (V σ "I"), Q (P σ "R"), Q (F σ "ni"), Q (V σ "nr"), Q (V σ "pkI"), Q (V σ "skR"), ?_, ?_⟩))))))))
    · simp only [field, Fact.inst, Term.inst, Term.subst, Term.substList, List.map_cons, List.map_nil,
        List.getElem?_cons_zero, Option.getD_some, Msg.cls_app, tailR0, tailR1, tailR2, tailR3,
        tailR4, tailR5, tailR6, tailR7, msg1, msg2, msg3, lit]
      rfl
    · unfold P; rw [hcR]; exact (policy ex).safe_pub cR
  · -- outRule
    obtain rfl := List.mem_singleton.mp hq
    exact ih outRule.premises[0] (.head _)
  · -- inRule
    change q ∈ [inRule.conclusions[0], inRule.actions[0]] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> exact ih inRule.premises[0] (.head _)
  · -- freshKRule
    obtain rfl := List.mem_singleton.mp hq
    obtain ⟨v, hv⟩ := fire.sorted ⟨"x", .fresh⟩
    change (policy ex).Safe (Q (F σ "x"))
    have hfx : Q (F σ "x") = Q (.fresh v) := by unfold F; rw [hv]
    rw [hfx, (policy ex).safe_fresh_iff]
    rintro (⟨_, hk, _⟩ | ⟨_, _, ⟨_, _, _, _, _, fp, e, _, _⟩, _⟩ | ⟨_, _, _, ⟨_, _, _, _, fp, e, _, _⟩, _⟩)
    · exact regKey_ne_freshK ex ok hk fire hfx
    · exact pgen_ne_freshK ex ok fp fire (hfx.trans e.symm)
    · exact pgen_ne_freshK ex ok fp fire (hfx.trans e.symm)
  · -- pubKRule
    obtain rfl := List.mem_singleton.mp hq
    obtain ⟨c, hc⟩ := fire.sorted ⟨"x", .pub⟩
    change (policy ex).Safe (Q (P σ "x"))
    unfold P; rw [hc]; exact (policy ex).safe_pub c
  · -- appKRule f
    obtain rfl := List.mem_singleton.mp hq
    let ts : List TheoryTerm := (List.range f.arity).map (fun k => Term.var (deductionArgVar k))
    have hsub : Term.substList Empty.elim (fun s => Term.pub (PubConst.const s)) σ ts =
        ts.map (Term.inst σ) := by
      clear hq ih fire
      induction ts with
      | nil => rfl
      | cons t rest ih' => simp only [Term.substList, List.map_cons, Term.inst, ih']
    have happ : field 0 ((⟨"K", true, [.app f.name ts]⟩ : Fact TheoryTerm).inst E σ) =
        app f.name.text (ts.map (fun t => Q (t.inst σ))) := by
      simp only [field, Fact.inst, Term.inst, Term.subst, List.map_cons, List.map_nil,
        List.getElem?_cons_zero, Option.getD_some]
      rw [Msg.cls_app, hsub, List.map_map]
      have hf : FunctionSymbolName.mk f.name.text = f.name := by cases f.name; rfl
      unfold app; rw [hf]; rfl
    change (policy ex).Safe _
    rw [happ]
    apply (policy ex).safe_apply
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    exact ih ⟨"K", true, [t]⟩ (List.mem_map.mpr ⟨t, ht, rfl⟩)
  · -- freshRule
    obtain rfl := List.mem_singleton.mp hq
    obtain ⟨v, hv⟩ := fire.sorted ⟨"x", .fresh⟩
    exact ⟨v, congrArg Q hv⟩

end Execution

theorem secrecy_proof : secrecy := by
  intro tr adm θ sorted
  rintro I _ R _ s _ j k ⟨hsec, hk⟩
  obtain ⟨ex, ok, rfl⟩ := adm.1
  change ex.trace.actionOccursAt (row "Secret" [Q I, Q R, Q s]) j at hsec
  change ex.trace.actionOccursAt (row "K" [Q s]) k at hk
  apply Classical.byContradiction
  intro hnone
  have hI : Honest ex (Q I) := fun t ht => hnone (.inl ⟨t, ht⟩)
  have hR : Honest ex (Q R) := fun t ht => hnone (.inr ⟨t, ht⟩)
  have hprot : Protected ex (Q s) :=
    (Execution.valid_action_invariant (T := deep) ok (Holds ex) (fun f m ih => step_holds ex ok f m ih) hsec) ⟨hI, hR⟩
  have hsafe : (policy ex).Safe (Q s) :=
    Execution.valid_action_invariant (T := deep) ok (Holds ex) (fun f m ih => step_holds ex ok f m ih) hk
  exact not_safe_of_protected ex hprot hsafe

end
end RoleScript.Proofs
