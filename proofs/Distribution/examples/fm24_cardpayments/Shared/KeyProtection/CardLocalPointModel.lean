import Distribution.examples.fm24_cardpayments.Shared.Authentication.CardLocalCredentials

namespace C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication.Point
open Tamarin.Semantics IssuerSafety Exposure
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev Flags := Bool × Bool
abbrev neutral : Flags := (false,false)
abbrev both : Flags := (true,true)
def add (a b : Flags) : Flags := (xor a.1 b.1,xor a.2 b.2)
private theorem addZero (a : Flags) : add a neutral = a := by
  rcases a with ⟨x,y⟩; simp [add,neutral]
private theorem shift (a b c : Flags) : add (add a c) b = add a (add b c) := by
  apply Prod.ext <;> exact (show ∀ x y z : Bool, xor (xor x z) y = xor x (xor y z) by decide) _ _ _

structure Tags where
  card : FV
  terminal : FV

def weight (s : Tags) (x : C) : Flags :=
  ((Exposure.model s.card).onClass (Exposure.respects (by decide +kernel) _) x [],
   (Exposure.model s.terminal).onClass (Exposure.respects (by decide +kernel) _) x [])

private theorem weightMul (s : Tags) (a b : C) : weight s (MsgE.applySym "mult" [a,b]) = add (weight s a) (weight s b) := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep a
  obtain ⟨y,rfl⟩ := Quotient.exists_rep b
  rw [← show cls (.app "mult" [x,y]) = MsgE.applySym "mult" [cls x,cls y] from Msg.cls_app ..]
  rfl

abbrev Points := List Bool → Flags → Bool
private abbrev Value := C × Points
def op (f : FunctionSymbolName) : Exposure.Op := if f.text = "KDF_SKi" then .first else Exposure.operation f

private def observe (s : Tags) (f : FunctionSymbolName) (xs : List Value) : Points :=
  let ordinary := fun p d => (op f).run (xs.map (fun x q => x.2 q d)) p
  if f.text = "exp" then
    match xs with
    | [x,y] => fun p d => x.2 p (add d (weight s y.1))
    | _ => ordinary
  else if f.text = "g" ∧ xs.isEmpty then fun _ d => decide (d = both)
  else ordinary

noncomputable def model (s : Tags) : EquationModel FV PV Value where
  fresh n := (cls (.fresh n),fun _ _ => false)
  pub a := (cls (.pub a),fun _ _ => false)
  app f xs := (MsgE.applySym f (xs.map Prod.fst),observe s f xs)

theorem message (s : Tags) (x : M) : ((model s).eval x).1 = cls x := by
  induction x using Msg.ind with
  | hfresh => rfl
  | hpub => rfl
  | happ f xs ih =>
    change _ = Msg.cls E (.app f xs)
    rw [Msg.cls_app]
    change MsgE.applySym f (((model s).evalList xs).map Prod.fst) = _
    rw [EquationModel.evalList_eq_map,List.map_map]
    exact congrArg (MsgE.applySym f) (List.map_congr_left ih)

private theorem repeated (s : Tags) (x y z : Value) :
    observe s "exp" [((MsgE.applySym "exp" [x.1,y.1]),observe s "exp" [x,y]),z] =
    observe s "exp" [x,(MsgE.applySym "mult" [y.1,z.1],observe s "mult" [y,z])] := by
  funext p d
  change x.2 p (add (add d (weight s z.1)) (weight s y.1)) = x.2 p (add d (weight s (MsgE.applySym "mult" [y.1,z.1])))
  rw [weightMul,shift]

theorem sound (s : Tags) : (model s).Respects E := by
  intro e he σ
  apply Prod.ext
  · rw [message,message]; exact Msg.cls_eq_iff.mpr (.inst he σ)
  · change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5],E[6],E[7],E[8],E[9],E[10],E[11],E[12],E[13],E[14],E[15]] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | rfl
      | funext p d; exact (Bool.xor_assoc ..).symm
      | funext p d; exact Bool.xor_comm ..
      | funext p d; exact Bool.xor_false ..
      | funext p d; exact Bool.xor_self ..
      | exact repeated s _ _ _
      | funext p d; exact congrArg _ (addZero d)

noncomputable def visible (s : Tags) (x : C) : Bits := fun p => ((model s).onClass (sound s) x).2 p neutral
abbrev Safe (s : Tags) (x : C) := visible s x = clear

abbrev dh (x y : M) : M := .app "exp" [x,y]
abbrev generator : M := .app "g" []
abbrev sessionKey (x : M) : M := .app "KDF_SKi" [x]

theorem agreedKey {s : Tags} (card terminal blind : M)
    (wc : weight s (cls card) = (true,false)) (wt : weight s (cls terminal) = (false,true))
    (wb : weight s (cls blind) = neutral) :
    visible s (cls (sessionKey (dh (dh (dh generator card) blind) terminal))) [] = true := by
  change decide (add (add (add neutral (weight s (((model s).eval terminal).1)))
    (weight s (((model s).eval blind).1))) (weight s (((model s).eval card).1)) = both) = true
  rw [message,message,message,wt,wb,wc]; decide

def symbol : ConstructorOccurrence.Pattern := { name := "exp", operation := op }

private abbrev bits (x : Value) : Bits := fun p => x.2 p neutral
private theorem ordinary (s : Tags) (f : FunctionSymbolName) (xs : List Value) (other : f.text ≠ "exp") :
    (fun p => observe s f xs p neutral) = (op f).run (xs.map bits) := by
  simp only [observe,ite_eq_right other]
  split
  · rename_i h
    cases xs with
    | nil => cases op f <;> rfl
    | cons x xs => simp at h
  · rfl

noncomputable def siteValue (s : Tags) (σ : GS) : ConstructorOccurrence.Site → Bits
  | .variable v => visible s (cls (σ v))
  | .application xs => visible s (cls (.app "exp" (xs.map (Term.inst σ))))

mutual
theorem encoded (s : Tags) (σ : GS) (t : TheoryTerm) :
    (ConstructorOccurrence.encode symbol t).eval (siteValue s σ) = visible s (cls (t.inst σ)) := by
  cases t with
  | fresh v => cases v
  | pub => rfl
  | var => rfl
  | app f xs =>
    rw [Term.inst_app]
    by_cases name : f.text = symbol.name
    · obtain rfl : f = "exp" := name
      rfl
    · rw [ConstructorOccurrence.encode,ite_eq_right name,ArgumentView.eval_expr,encodedList]
      change (op f).run _ = bits ((model s).eval (.app f (xs.map (Term.inst σ))))
      rw [EquationModel.eval,EquationModel.evalList_eq_map]
      change (op f).run (xs.map (fun x => bits ((model s).eval (x.inst σ)))) =
        (fun p => observe s f ((xs.map (Term.inst σ)).map (model s).eval) p neutral)
      simpa only [List.map_map,Function.comp_def] using (ordinary s f ((xs.map (Term.inst σ)).map (model s).eval) name).symm

theorem encodedList (s : Tags) (σ : GS) (ts : List TheoryTerm) :
    (ConstructorOccurrence.encodeList symbol ts).map (Expr.eval (siteValue s σ)) =
    ts.map (fun x => visible s (cls (x.inst σ))) := by
  cases ts with
  | nil => rfl
  | cons t ts => simp only [ConstructorOccurrence.encodeList,List.map_cons,encoded,encodedList]
end

end C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication.Point
