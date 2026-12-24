import External.ble_sc_pairing.BLE_SC_KeyboardDisplay_KeyboardDisplay.Columns
import TamarinDyLean.ProtocolProofs.AllocationSlots
import TamarinDyLean.ProtocolProofs.PremiseBefore

namespace BLE_SC_JW_NC_PE_OOB.Secrecy
open Tamarin.Semantics Basics
open scoped Classical

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/-- At each pair projection: an exponent weight modulo three, observations of the base after
zero, one or two further exponent weights, whether the value is the capability
`'KeyboardDisplay'` or the key size `'7'`, and two marks for the responder's and the
initiator's nonce. -/
@[ext] structure Sample where
  w : Fin 3
  obs : Fin 3 → Bool
  kd : Bool
  seven : Bool
  nm : Bool
  am : Bool

abbrev View := List Bool → Sample

def blank : Sample := ⟨0,fun _ => false,false,false,false,false⟩
def zero : View := fun _ => blank
def nameView (c : PV) : View :=
  fun _ => ⟨0,fun d => decide (d = 2),decide (c = "KeyboardDisplay".toUTF8),decide (c = "7".toUTF8),false,false⟩
def atom (s n a : Bool) : View := fun _ => ⟨if s then 1 else 0,fun _ => false,false,false,n,a⟩
def pairV (x y : View) : View
  | [] => blank
  | false :: p => x p
  | true :: p => y p
def mul (x y : View) : View := fun p => ⟨(x p).w + (y p).w,fun d => xor ((x p).obs d) ((y p).obs d),
  xor (x p).kd (y p).kd,xor (x p).seven (y p).seven,xor (x p).nm (y p).nm,xor (x p).am (y p).am⟩
def inv (x : View) : View := fun p => ⟨-(x p).w,(x p).obs,(x p).kd,(x p).seven,(x p).nm,(x p).am⟩
def power (x y : View) : View :=
  fun p => ⟨(x p).w,fun d => (x p).obs (d + (y []).w),(x p).kd,(x p).seven,(x p).nm,(x p).am⟩
def marked (x : View) : Bool := (x []).obs 0
def combine (x : View) : View := fun _ => ⟨0,fun _ => marked x,false,false,false,false⟩
def commit (a n : View) : View := fun _ => ⟨0,fun _ => false,false,false,(n []).nm && !((a []).obs 1),false⟩

def operation (f : FunctionSymbolName) (xs : List View) : View :=
  match f.text,xs with
  | "pair",[a,b] => pairV a b
  | "fst",[a] => fun p => a (false :: p)
  | "snd",[a] => fun p => a (true :: p)
  | "exp",[a,b] => power a b
  | "mult",[a,b] => mul a b
  | "inv",[a] => inv a
  | "senc",[m,_] => m
  | "sdec",[c,_] => c
  | "f4",[a,_,n,_] => commit a n
  | "f5",[k,_,_,_,_] => combine k
  | "f6",[k,_,_,_,c,_,_] => if (c []).kd then zero else combine k
  | "resize",[x,s] => if (s []).seven then zero else x
  | _,_ => zero

def model (s n a : FV → Bool) : EquationModel FV PV View := ⟨fun x => atom (s x) (n x) (a x),nameView,operation⟩

private theorem wAssoc : ∀ a b c : Fin 3, (a+b)+c = a+(b+c) := by decide
private theorem wComm : ∀ a b : Fin 3, a+b = b+a := by decide
private theorem wZero : ∀ a : Fin 3, a+0 = a := by decide
private theorem wInv : ∀ a : Fin 3, a+(-a) = 0 := by decide

theorem mulAssoc (x y z : View) : mul x (mul y z) = mul (mul x y) z := by
  funext p
  apply Sample.ext
  · exact (wAssoc ..).symm
  · funext d; exact (Bool.xor_assoc ..).symm
  all_goals exact (Bool.xor_assoc ..).symm

theorem mulComm (x y : View) : mul x y = mul y x := by
  funext p
  apply Sample.ext
  · exact wComm ..
  · funext d; exact Bool.xor_comm ..
  all_goals exact Bool.xor_comm ..

theorem mulZero (x : View) : mul x zero = x := by
  funext p
  apply Sample.ext
  · exact wZero _
  · funext d; exact Bool.xor_false _
  all_goals exact Bool.xor_false _

theorem mulInv (x : View) : mul x (inv x) = zero := by
  funext p
  apply Sample.ext
  · exact wInv _
  · funext d; exact Bool.xor_self _
  all_goals exact Bool.xor_self _

theorem invInv (x : View) : inv (inv x) = x := by
  funext p
  apply Sample.ext
  · exact (show ∀ a : Fin 3, -(-a) = a from by decide) _
  all_goals rfl

theorem invZero : inv zero = zero := by
  funext p
  apply Sample.ext
  · exact (show -(0 : Fin 3) = 0 from by decide)
  all_goals rfl

theorem mulInvInv (x y : View) : mul (inv x) (inv y) = inv (mul x y) := by
  funext p
  apply Sample.ext
  · exact (show ∀ a b : Fin 3, (-a) + (-b) = -(a+b) from by decide) _ _
  all_goals rfl

theorem invMulCancel (x y : View) : mul (inv (mul x y)) y = inv x := by
  funext p
  apply Sample.ext
  · exact (show ∀ a b : Fin 3, -(a+b) + b = -a from by decide) _ _
  · funext d; exact Exposure.bitCancelRight ..
  all_goals exact Exposure.bitCancelRight ..

theorem invMulInv (x y : View) : inv (mul (inv x) y) = mul x (inv y) := by
  funext p
  apply Sample.ext
  · exact (show ∀ a b : Fin 3, -((-a)+b) = a+(-b) from by decide) _ _
  all_goals rfl

theorem mulCancel (x y : View) : mul x (mul (inv x) y) = y := by
  funext p
  apply Sample.ext
  · exact (show ∀ a b : Fin 3, a+((-a)+b) = b from by decide) _ _
  · funext d; exact Exposure.bitCancelLeft ..
  all_goals exact Exposure.bitCancelLeft ..

theorem mulInvAssoc (x y z : View) : mul (inv x) (mul (inv y) z) = mul (inv (mul x y)) z := by
  funext p
  apply Sample.ext
  · exact (show ∀ a b c : Fin 3, (-a)+((-b)+c) = -(a+b)+c from by decide) _ _ _
  · funext d; exact (Bool.xor_assoc ..).symm
  all_goals exact (Bool.xor_assoc ..).symm

theorem mulCancelMiddle (x y z : View) : mul (inv (mul x y)) (mul y z) = mul (inv x) z := by
  funext p
  apply Sample.ext
  · exact (show ∀ a b c : Fin 3, -(a+b)+(b+c) = (-a)+c from by decide) _ _ _
  · funext d; exact Exposure.bitCancelMiddle ..
  all_goals exact Exposure.bitCancelMiddle ..

theorem powerPower (x a b : View) : power (power x a) b = power x (mul a b) := by
  funext p
  apply Sample.ext
  · rfl
  · funext d
    change (x p).obs ((d + (b []).w) + (a []).w) = (x p).obs (d + ((a []).w + (b []).w))
    rw [wAssoc,wComm (b []).w (a []).w]
  all_goals rfl

theorem powerZero (x : View) : power x zero = x := by
  funext p
  apply Sample.ext
  · rfl
  · funext d
    exact congrArg (x p).obs (wZero d)
  all_goals rfl

theorem respects (s n a : FV → Bool) : (model s n a).Respects E := by
  intro e he σ
  change e ∈ [E[0],E[1],E[2]] ++ dhBasis at he
  simp only [dhBasis, acEqs, dhIdentities, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_assoc] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · rfl
  · exact mulAssoc ..
  · exact mulComm ..
  · exact powerPower ..
  · exact powerZero ..
  · exact mulZero ..
  · exact mulInv ..
  · rfl


/-! Two notions of what the network may know. `goodF` says that a value carries no exponent
weight and is not marked; `goodP` says that it carries neither nonce mark. -/

def goodF (s : Sample) : Prop := s.w = 0 ∧ s.obs 0 = false
def goodP (s : Sample) : Prop := s.nm = false ∧ s.am = false
def Pub (good : Sample → Prop) (x : View) : Prop := ∀ p, good (x p)

theorem blankF : goodF blank := ⟨rfl,rfl⟩
theorem blankP : goodP blank := ⟨rfl,rfl⟩

theorem pairPub {good : Sample → Prop} (hb : good blank) {x y : View} (hx : Pub good x) (hy : Pub good y) :
    Pub good (pairV x y) := by
  rintro (_ | ⟨b,p⟩)
  · exact hb
  · cases b
    · exact hx p
    · exact hy p

theorem zeroPub {good : Sample → Prop} (hb : good blank) : Pub good zero := fun _ => hb

theorem namePubF (c : PV) : Pub goodF (nameView c) := fun _ => ⟨rfl,rfl⟩
theorem namePubP (c : PV) : Pub goodP (nameView c) := fun _ => ⟨rfl,rfl⟩

theorem combinePubF {k : View} (h : marked k = false) : Pub goodF (combine k) := fun _ => ⟨rfl,h⟩
theorem combinePubP (k : View) : Pub goodP (combine k) := fun _ => ⟨rfl,rfl⟩
theorem commitPubF (a n : View) : Pub goodF (commit a n) := fun _ => ⟨rfl,rfl⟩

theorem opF (f : FunctionSymbolName) (xs : List View) (all : ∀ x ∈ xs, Pub goodF x) :
    Pub goodF (operation f xs) := by
  unfold operation
  split
  · exact pairPub blankF (all _ (by simp)) (all _ (by simp))
  · exact fun p => all _ (by simp) (false :: p)
  · exact fun p => all _ (by simp) (true :: p)
  · rename_i a b _
    intro p
    have right := (all b (by simp) []).1
    refine ⟨(all a (by simp) p).1,?_⟩
    change (a p).obs (0 + (b []).w) = false
    rw [right]
    exact (all a (by simp) p).2
  · rename_i a b _
    intro p
    obtain ⟨w,h⟩ := all a (by simp) p
    obtain ⟨w',h'⟩ := all b (by simp) p
    refine ⟨?_,?_⟩
    · change (a p).w + (b p).w = 0
      rw [w,w']; rfl
    · change xor ((a p).obs 0) ((b p).obs 0) = false
      rw [h,h']; rfl
  · rename_i a _
    intro p
    obtain ⟨w,h⟩ := all a (by simp) p
    refine ⟨?_,h⟩
    change -(a p).w = 0
    rw [w]; rfl
  · exact all _ (by simp)
  · exact all _ (by simp)
  · exact commitPubF _ _
  · rename_i k _ _ _ _ _
    exact combinePubF (all k (by simp) []).2
  · rename_i k _ _ _ _ _ _ _
    split
    · exact zeroPub blankF
    · exact combinePubF (all k (by simp) []).2
  · split
    · exact zeroPub blankF
    · exact all _ (by simp)
  · exact zeroPub blankF

theorem opP (f : FunctionSymbolName) (xs : List View) (all : ∀ x ∈ xs, Pub goodP x) :
    Pub goodP (operation f xs) := by
  unfold operation
  split
  · exact pairPub blankP (all _ (by simp)) (all _ (by simp))
  · exact fun p => all _ (by simp) (false :: p)
  · exact fun p => all _ (by simp) (true :: p)
  · rename_i a _ _
    exact fun p => all a (by simp) p
  · rename_i a b _
    intro p
    obtain ⟨n,h⟩ := all a (by simp) p
    obtain ⟨n',h'⟩ := all b (by simp) p
    refine ⟨?_,?_⟩
    · change xor (a p).nm (b p).nm = false
      rw [n,n']; rfl
    · change xor (a p).am (b p).am = false
      rw [h,h']; rfl
  · rename_i a _
    exact fun p => all a (by simp) p
  · exact all _ (by simp)
  · exact all _ (by simp)
  · rename_i a _ n _ _
    intro _
    refine ⟨?_,rfl⟩
    change ((n []).nm && !((a []).obs 1)) = false
    rw [(all n (by simp) []).1]; rfl
  · exact combinePubP _
  · split
    · exact zeroPub blankP
    · exact combinePubP _
  · split
    · exact zeroPub blankP
    · exact all _ (by simp)
  · exact zeroPub blankP


def structuralF : List String := ["pair","fst","snd","exp","mult","inv","senc","sdec","f5","f6","resize"]
def headF : List String := ["inv","fst","snd","senc","sdec","f5","f6","resize"]
def structuralP : List String := ["pair","fst","snd","exp","mult","inv","senc","sdec","f4","resize"]
def headP : List String := ["exp","inv","fst","snd","senc","sdec","resize"]

theorem otherF (f : FunctionSymbolName) (xs : List View) (h : structuralF.contains f.text = false) :
    Pub goodF (operation f xs) := by
  unfold operation
  split <;> (try (rename_i heq; simp [heq,structuralF] at h)) <;> first | exact zeroPub blankF | exact commitPubF _ _ | skip

theorem otherP (f : FunctionSymbolName) (xs : List View) (h : structuralP.contains f.text = false) :
    Pub goodP (operation f xs) := by
  unfold operation
  split <;> (try (rename_i heq; simp [heq,structuralP] at h)) <;> first | exact zeroPub blankP | exact combinePubP _ | skip
  all_goals split <;> first | exact zeroPub blankP | exact combinePubP _

theorem headOpF (f : FunctionSymbolName) (xs : List View) (h : headF.contains f.text = true)
    (head : ∀ x ∈ xs.head?, Pub goodF x) : Pub goodF (operation f xs) := by
  unfold operation
  split <;> (try (rename_i heq; simp [heq,headF] at h)) <;> first | exact zeroPub blankF | skip
  · exact fun p => head _ rfl (false :: p)
  · exact fun p => head _ rfl (true :: p)
  · rename_i _ a
    intro p
    obtain ⟨w,h⟩ := head a rfl p
    refine ⟨?_,h⟩
    change -(a p).w = 0
    rw [w]; rfl
  · exact head _ rfl
  · exact head _ rfl
  · exact combinePubF (head _ rfl []).2
  · split
    · exact zeroPub blankF
    · exact combinePubF (head _ rfl []).2
  · split
    · exact zeroPub blankF
    · exact head _ rfl

theorem headOpP (f : FunctionSymbolName) (xs : List View) (h : headP.contains f.text = true)
    (head : ∀ x ∈ xs.head?, Pub goodP x) : Pub goodP (operation f xs) := by
  unfold operation
  split <;> (try (rename_i heq; simp [heq,headP] at h)) <;> first | exact zeroPub blankP | skip
  · exact fun p => head _ rfl (false :: p)
  · exact fun p => head _ rfl (true :: p)
  · exact fun p => head _ rfl p
  · exact fun p => head _ rfl p
  · exact head _ rfl
  · exact head _ rfl
  · split
    · exact zeroPub blankP
    · exact head _ rfl

theorem f6kdF (f : FunctionSymbolName) (xs : List View) (hf : f.text = "f6") (d : View) (kd : ((xs.getD 4 d) []).kd = true) :
    Pub goodF (operation f xs) := by
  unfold operation
  split <;> (try (rename_i heq; simp [heq] at hf)) <;> first | exact zeroPub blankF | skip
  simp only [List.getD_cons_succ,List.getD_cons_zero] at kd
  simp only [kd,ite_true]
  exact zeroPub blankF

theorem sevenF (f : FunctionSymbolName) (xs : List View) (hf : f.text = "resize") (d : View)
    (seven : ((xs.getD 1 d) []).seven = true) : Pub goodF (operation f xs) := by
  unfold operation
  split <;> (try (rename_i heq; simp [heq] at hf)) <;> first | exact zeroPub blankF | skip
  simp only [List.getD_cons_succ,List.getD_cons_zero] at seven
  simp only [seven,ite_true]
  exact zeroPub blankF

theorem sevenP (f : FunctionSymbolName) (xs : List View) (hf : f.text = "resize") (d : View)
    (seven : ((xs.getD 1 d) []).seven = true) : Pub goodP (operation f xs) := by
  unfold operation
  split <;> (try (rename_i heq; simp [heq] at hf)) <;> first | exact zeroPub blankP | skip
  simp only [List.getD_cons_succ,List.getD_cons_zero] at seven
  simp only [seven,ite_true]
  exact zeroPub blankP

theorem genF (f : FunctionSymbolName) (c : PV) (y : View) (hf : f.text = "exp") (hy : (y []).w ≠ 2) :
    Pub goodF (operation f [nameView c,y]) := by
  unfold operation
  rw [hf]
  intro p
  refine ⟨rfl,?_⟩
  change decide (0 + (y []).w = 2) = false
  rw [show (0 : Fin 3) + (y []).w = (y []).w from (show ∀ a : Fin 3, 0 + a = a from by decide) _]
  exact decide_eq_false hy

theorem f4P (f : FunctionSymbolName) (xs : List View) (hf : f.text = "f4") (d : View)
    (h : ((xs.getD 2 d) []).nm = false ∨ ((xs.getD 0 d) []).obs 1 = true) : Pub goodP (operation f xs) := by
  unfold operation
  split <;> (try (rename_i heq; simp [heq] at hf)) <;> first | exact zeroPub blankP | skip
  rename_i a _ n _
  simp only [List.getD_cons_succ,List.getD_cons_zero] at h
  intro _
  refine ⟨?_,rfl⟩
  change ((n []).nm && !((a []).obs 1)) = false
  rcases h with h | h <;> simp [h]


/-! The selected secrets are the devices' Diffie-Hellman secrets: the second fresh value of a
step that creates a device. -/

def frFact (x : Var) : Fact TheoryTerm := ⟨"Fr",false,[.var x]⟩
def concludesDevice (r : Rule) : Bool := r.conclusions.any (·.name == "Device")

noncomputable def skSel (ex : Exe) (n : FV) : Bool := decide (∃ j r σ x, Execution.Fired T ex j r σ ∧ r ∈ rules ∧
  concludesDevice r = true ∧ r.premises[1]? = some (frFact x) ∧ cls (σ x) = cls (.fresh n))

noncomputable abbrev view (ex : Exe) (nm am : FV → Bool) : Q → View :=
  (model (skSel ex) nm am).onClass (respects (skSel ex) nm am)

/-! The columns. -/

def early : List String := ["State_Scaned","InitDReqPairing"]
def lateInit : List String := Network.initStates.filter (fun s => !early.contains s)
def lateStates : List String := lateInit ++ Network.respStates
/-- State columns other than the own secret, the shared key, the passkeys, the MAC key and the
initiator's long-term key. -/
def respCols : List Nat := (List.range 24).filter (fun n => n != 9 && n != 11 && n != 12 && n != 13 && n != 16)
def initCols : List Nat := respCols.filter (· != 17)
def pubColsF : Exposure.Columns := [("In",[0]),("K",[0]),("Out",[0]),("Device",[0,1,2,3,4,6]),
  ("State_Scaned",[0,1,2,3,5,6]),("InitDReqPairing",[0,1,2,3,4,5,6])] ++ lateInit.map (·,initCols) ++
  Network.respStates.map (·,respCols)
def skCols : Exposure.Columns := [("Device",[5]),("State_Scaned",[4]),("InitDReqPairing",[7])] ++ lateStates.map (·,[9])
abbrev kdCols : Exposure.Columns := Network.kdCols

def KD (x : View) : Prop := (x []).kd = true
def Sk (x : View) : Prop := (x []).w = 1

def safeF (ex : Exe) (nm am : FV → Bool) (f : GFact FV PV E) : Prop :=
  (∀ x ∈ Exposure.select pubColsF f, Pub goodF (view ex nm am x)) ∧
  (∀ x ∈ Exposure.select kdCols f, KD (view ex nm am x)) ∧
  (∀ x ∈ Exposure.select skCols f, Sk (view ex nm am x))

/-! The check. -/

def knownF (r : Rule) : List TheoryTerm := (r.premises.flatMap (Exposure.select pubColsF)).flatMap Network.reach
def knownKd (r : Rule) : List TheoryTerm := r.premises.flatMap (Exposure.select kdCols)
def knownSk (r : Rule) : List TheoryTerm := r.premises.flatMap (Exposure.select skCols)
def kdTerm (r : Rule) (t : TheoryTerm) : Bool := t == .pub "KeyboardDisplay" || (knownKd r).contains t

def freshF (r : Rule) (x : Var) : Bool :=
  x.sort == .fresh && r.premises.contains (frFact x) && (!concludesDevice r || r.premises[0]? == some (frFact x))
def varOKF (r : Rule) (x : Var) : Bool := (knownF r).contains (.var x) || x.sort == .pub || freshF r x

def skVar (r : Rule) : TheoryTerm → Bool
  | .var x => x.sort == .fresh && concludesDevice r && r.premises[1]? == some (frFact x)
  | _ => false
def skTerm (r : Rule) (t : TheoryTerm) : Bool := (knownSk r).contains t || skVar r t

def genOK : List TheoryTerm → Bool
  | [.pub _,.var x] => x.sort == .fresh
  | _ => false

mutual
def pubOKF (r : Rule) : TheoryTerm → Bool
  | .fresh e => nomatch e
  | .pub _ => true
  | .var x => varOKF r x
  | .app f args =>
    if !structuralF.contains f.text then true
    else if f.text = "f6" && kdTerm r (args.getD 4 (.pub "")) then true
    else if f.text = "resize" && args.getD 1 (.pub "") == .pub "7" then true
    else if f.text = "exp" && genOK args then true
    else if headF.contains f.text then pubOKFHead r args
    else pubOKFAll r args
def pubOKFAll (r : Rule) : List TheoryTerm → Bool
  | [] => true
  | t :: ts => pubOKF r t && pubOKFAll r ts
def pubOKFHead (r : Rule) : List TheoryTerm → Bool
  | [] => true
  | t :: _ => pubOKF r t
end

def ruleOKF (r : Rule) : Bool :=
  Network.vacuous r || Columns.blocked r ||
    (((r.conclusions ++ r.actions).flatMap (Exposure.select pubColsF)).all (pubOKF r) &&
     ((r.conclusions ++ r.actions).flatMap (Exposure.select kdCols)).all (kdTerm r) &&
     ((r.conclusions ++ r.actions).flatMap (Exposure.select skCols)).all (skTerm r))

theorem checkedF : rules.all ruleOKF = true := by decide +kernel

theorem deviceShape : rules.all (fun r => !concludesDevice r || match r.premises with
    | ⟨"Fr",false,[.var _]⟩ :: ⟨"Fr",false,[.var _]⟩ :: _ => true
    | _ => false) = true := by decide +kernel

/-! Soundness of the check. -/

section Soundness
variable {ex : Exe} {nm am : FV → Bool}

theorem viewApp (σ : GSubst FV PV) (f : FunctionSymbolName) (args : List TheoryTerm) :
    view ex nm am (cls ((Term.app f args : TheoryTerm).inst σ)) =
      operation f (args.map (fun a => view ex nm am (cls (a.inst σ)))) := by
  rw [Term.inst_app]
  change operation f ((model (skSel ex) nm am).evalList (args.map (Term.inst σ))) = _
  rw [EquationModel.evalList_eq_map,List.map_map]
  rfl

theorem viewFresh (n : FV) : view ex nm am (cls (.fresh n)) = atom (skSel ex n) (nm n) (am n) := rfl
theorem viewPub (c : PV) : view ex nm am (cls (.pub c)) = nameView c := rfl

theorem pairOp (f : FunctionSymbolName) (hf : f.text = "pair") (a b : View) : operation f [a,b] = pairV a b := by
  unfold operation; rw [hf]; rfl

theorem sencOp (f : FunctionSymbolName) (hf : f.text = "senc") (a b : View) : operation f [a,b] = a := by
  unfold operation; rw [hf]; rfl

section Reach
variable {good : Sample → Prop} (σ : GSubst FV PV)

mutual
theorem reachSound : (s : TheoryTerm) → Pub good (view ex nm am (cls (s.inst σ))) →
    ∀ t ∈ Network.reach s, Pub good (view ex nm am (cls (t.inst σ)))
  | .fresh e, _ => nomatch e
  | .pub _, hs => by intro t h; simp only [Network.reach,List.mem_singleton] at h; subst h; exact hs
  | .var _, hs => by intro t h; simp only [Network.reach,List.mem_singleton] at h; subst h; exact hs
  | .app f args, hs => by
    intro t h
    simp only [Network.reach,List.mem_cons] at h
    rcases h with rfl | h
    · exact hs
    · rw [viewApp] at hs
      split at h
      · rename_i hf
        exact reachPairSound f args hf hs t h
      · split at h
        · rename_i _ hf
          exact reachSencSound f args hf hs t h
        · simp at h
theorem reachPairSound (f : FunctionSymbolName) : (args : List TheoryTerm) → f.text = "pair" →
    Pub good (operation f (args.map (fun a => view ex nm am (cls (a.inst σ))))) →
    ∀ t ∈ Network.reachPair args, Pub good (view ex nm am (cls (t.inst σ)))
  | [a,b], hf, hs => by
    intro t h
    simp only [Network.reachPair,List.mem_append] at h
    simp only [List.map_cons,List.map_nil,pairOp f hf] at hs
    rcases h with h | h
    · exact reachSound a (fun p => hs (false :: p)) t h
    · exact reachSound b (fun p => hs (true :: p)) t h
  | [], _, _ => by intro t h; simp [Network.reachPair] at h
  | [_], _, _ => by intro t h; simp [Network.reachPair] at h
  | _ :: _ :: _ :: _, _, _ => by intro t h; simp [Network.reachPair] at h
theorem reachSencSound (f : FunctionSymbolName) : (args : List TheoryTerm) → f.text = "senc" →
    Pub good (operation f (args.map (fun a => view ex nm am (cls (a.inst σ))))) →
    ∀ t ∈ Network.reachSenc args, Pub good (view ex nm am (cls (t.inst σ)))
  | [a,_], hf, hs => by
    intro t h
    simp only [Network.reachSenc] at h
    simp only [List.map_cons,List.map_nil,sencOp f hf] at hs
    exact reachSound a hs t h
  | [], _, _ => by intro t h; simp [Network.reachSenc] at h
  | [_], _, _ => by intro t h; simp [Network.reachSenc] at h
  | _ :: _ :: _ :: _, _, _ => by intro t h; simp [Network.reachSenc] at h
end

end Reach

theorem getDMap {α β : Type} (g : α → β) (d : α) : (l : List α) → (n : Nat) → (l.map g).getD n (g d) = g (l.getD n d)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, n+1 => getDMap g d l n

variable (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i : Nat} {r : Rule} {σ : GSubst FV PV}
  (fire : Execution.Fired T ex i r σ) (hr : r ∈ rules) (pre : ∀ p ∈ r.premises, safeF ex nm am (p.inst E σ))

include pre in
theorem knownFSound {t : TheoryTerm} (h : t ∈ knownF r) : Pub goodF (view ex nm am (cls (t.inst σ))) := by
  obtain ⟨s,hs,mem⟩ := List.mem_flatMap.mp h
  obtain ⟨p,hp,sel⟩ := List.mem_flatMap.mp hs
  refine reachSound (good := goodF) σ s ?_ t mem
  apply (pre p hp).1
  rw [Exposure.select_inst]
  exact List.mem_map_of_mem sel

include pre in
theorem knownKdSound {t : TheoryTerm} (h : t ∈ knownKd r) : KD (view ex nm am (cls (t.inst σ))) := by
  obtain ⟨p,hp,mem⟩ := List.mem_flatMap.mp h
  apply (pre p hp).2.1
  rw [Exposure.select_inst]
  exact List.mem_map_of_mem mem

include pre in
theorem knownSkSound {t : TheoryTerm} (h : t ∈ knownSk r) : Sk (view ex nm am (cls (t.inst σ))) := by
  obtain ⟨p,hp,mem⟩ := List.mem_flatMap.mp h
  apply (pre p hp).2.2
  rw [Exposure.select_inst]
  exact List.mem_map_of_mem mem

include pre in
theorem kdTermSound {t : TheoryTerm} (h : kdTerm r t = true) : KD (view ex nm am (cls (t.inst σ))) := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · obtain rfl := beq_iff_eq.mp h
    change decide (PubConst.const "KeyboardDisplay" = "KeyboardDisplay".toUTF8) = true
    exact decide_eq_true rfl
  · exact knownKdSound pre (List.contains_iff_mem.mp h)

theorem concludesDeviceNames (r : Rule) : concludesDevice r = (r.conclusions.map (·.name)).any (· == "Device") := by
  simp [concludesDevice,List.any_map,Function.comp_def]

theorem frInst (x : Var) (σ : GSubst FV PV) : (frFact x).inst E σ = ⟨"Fr",false,[cls (σ x)]⟩ := rfl

include valid fire in
/-- A fresh value that a step draws is a device secret only in the second slot of a device's
creation. -/
theorem unselected {x : Var} {n : FV} (value : σ x = .fresh n) (has : frFact x ∈ r.premises)
    (other : concludesDevice r = false ∨ r.premises[0]? = some (frFact x)) : skSel ex n = false := by
  apply decide_eq_false
  rintro ⟨j,r',σ',y,made,hr',dev,slot,eq⟩
  have a : (⟨"Fr",false,[cls (σ x)]⟩ : GFact FV PV E) ∈ (r.inst E σ).premises := List.mem_map_of_mem (f := Fact.inst E σ) has
  have b : (⟨"Fr",false,[cls (σ' y)]⟩ : GFact FV PV E) ∈ (r'.inst E σ').premises :=
    List.mem_map_of_mem (f := Fact.inst E σ') (List.mem_of_getElem? slot)
  have same := fire.sameAllocation made valid clean (by rw [value]; exact eq.symm) a b
  have names : r.conclusions.map (·.name) = r'.conclusions.map (·.name) := by
    have := congrArg (fun g : GroundRuleInstance FV PV E => g.conclusions.map (·.name)) same
    simpa [Rule.inst,List.map_map,Function.comp_def,Fact.inst] using this
  rcases other with nd | first
  · have : concludesDevice r = concludesDevice r' := by
      rw [concludesDeviceNames,concludesDeviceNames r',names]
    rw [nd,dev] at this
    exact Bool.false_ne_true this
  · have shape := List.all_eq_true.mp deviceShape r' hr'
    rw [dev] at shape
    simp only [Bool.not_true,Bool.false_or] at shape
    split at shape
    · rename_i z w tl hprem
      rw [hprem] at slot
      simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq,frFact] at slot
      have slot0 := congrArg (fun g : GroundRuleInstance FV PV E => g.premises[0]?) same
      simp only [Rule.inst,List.getElem?_map,first,hprem,List.getElem?_cons_zero,Option.map_some,
        Option.some.injEq,frInst] at slot0
      have z0 : cls (σ x) = cls (σ' z) := by
        have := congrArg (fun f : GFact FV PV E => f.args) slot0
        simp only [Fact.inst,List.map_cons,List.map_nil,List.cons.injEq,and_true] at this
        exact this.trans (Term.inst_var σ' z ▸ rfl)
      have two : [(⟨"Fr",false,[cls (σ' z)]⟩ : GFact FV PV E),⟨"Fr",false,[cls (σ' y)]⟩].Sublist (r'.inst E σ').premises := by
        simp only [Rule.inst,hprem,List.map_cons]
        have yw : y = w := by
          have := congrArg (fun f : Fact TheoryTerm => f.args) slot
          simp only [List.cons.injEq,Term.var.injEq,and_true] at this
          exact this.symm
        subst yw
        exact .cons_cons _ (.cons_cons _ (List.nil_sublist _))
      exact (made.firingAt valid).distinctFreshPremises clean two (z0.symm.trans (by rw [value]; exact eq.symm))
    · contradiction

theorem genShape {args : List TheoryTerm} (h : genOK args = true) : ∃ c x, args = [.pub c,.var x] ∧ x.sort = .fresh := by
  unfold genOK at h
  split at h
  · rename_i c x
    exact ⟨c,x,rfl,beq_iff_eq.mp h⟩
  · contradiction

theorem atomF (n a : Bool) : Pub goodF (atom false n a) := fun _ => ⟨rfl,rfl⟩

include valid fire pre in
theorem varSoundF {x : Var} (h : varOKF r x = true) : Pub goodF (view ex nm am (cls (σ x))) := by
  simp only [varOKF,Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact knownFSound pre (t := .var x) (List.contains_iff_mem.mp h)
  · obtain ⟨c,value⟩ := (beq_iff_eq.mp h) ▸ fire.sorted x
    rw [value]
    exact namePubF _
  · simp only [freshF,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem,Bool.or_eq_true,Bool.not_eq_true'] at h
    obtain ⟨⟨sort,has⟩,other⟩ := h
    obtain ⟨n,value⟩ := sort ▸ fire.sorted x
    rw [value,viewFresh,unselected valid fire value has (other.imp id (fun h => by simpa using h))]
    exact atomF _ _

include fire hr pre in
theorem skTermSound {t : TheoryTerm} (h : skTerm r t = true) : Sk (view ex nm am (cls (t.inst σ))) := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact knownSkSound pre (List.contains_iff_mem.mp h)
  · unfold skVar at h
    split at h
    · rename_i x _
      simp only [Bool.and_eq_true,beq_iff_eq] at h
      obtain ⟨⟨sort,dev⟩,slot⟩ := h
      obtain ⟨n,value⟩ := sort ▸ fire.sorted x
      have on : skSel ex n = true := decide_eq_true ⟨i,r,σ,x,fire,hr,dev,slot,by rw [value]⟩
      change Sk (view ex nm am (cls (σ x)))
      rw [value,viewFresh,on]
      rfl
    · contradiction

mutual
theorem pubOKFSound (valid : ex.Valid T.sig T.protocolAndDeductionRules) (fire : Execution.Fired T ex i r σ)
    (pre : ∀ p ∈ r.premises, safeF ex nm am (p.inst E σ)) :
    (t : TheoryTerm) → pubOKF r t = true → Pub goodF (view ex nm am (cls (t.inst σ)))
  | .fresh e, _ => nomatch e
  | .pub c, _ => namePubF _
  | .var _, h => varSoundF valid fire pre h
  | .app f args, h => by
    rw [viewApp]
    simp only [pubOKF] at h
    split at h
    · rename_i hs
      exact otherF f _ (by simpa using hs)
    · split at h
      · rename_i _ k
        simp only [Bool.and_eq_true,decide_eq_true_eq] at k
        apply f6kdF f _ k.1 (view ex nm am (cls ((Term.pub "" : TheoryTerm).inst σ)))
        rw [getDMap]
        exact kdTermSound pre k.2
      · split at h
        · rename_i _ _ k
          simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at k
          apply sevenF f _ k.1 (view ex nm am (cls ((Term.pub "" : TheoryTerm).inst σ)))
          rw [getDMap,k.2]
          change decide (PubConst.const "7" = "7".toUTF8) = true
          exact decide_eq_true rfl
        · split at h
          · rename_i _ _ _ k
            simp only [Bool.and_eq_true,decide_eq_true_eq] at k
            obtain ⟨hf,g⟩ := k
            obtain ⟨c,x,rfl,sort⟩ := genShape g
            obtain ⟨n,value⟩ := sort ▸ fire.sorted x
            simp only [List.map_cons,List.map_nil]
            rw [Term.inst_var,value,viewFresh]
            exact genF f (PubConst.const c) (atom (skSel ex n) (nm n) (am n)) hf
              (by change (if skSel ex n then (1 : Fin 3) else 0) ≠ 2; split <;> decide)
          · split at h
            · rename_i _ _ _ _ hh
              exact headOpF f _ hh (pubOKFHeadSound valid fire pre args h)
            · exact opF f _ (pubOKFAllSound valid fire pre args h)
theorem pubOKFAllSound (valid : ex.Valid T.sig T.protocolAndDeductionRules) (fire : Execution.Fired T ex i r σ)
    (pre : ∀ p ∈ r.premises, safeF ex nm am (p.inst E σ)) : (args : List TheoryTerm) → pubOKFAll r args = true →
    ∀ x ∈ args.map (fun a => view ex nm am (cls (a.inst σ))), Pub goodF x
  | [], _ => by simp
  | t :: ts, h => by
    simp only [pubOKFAll,Bool.and_eq_true] at h
    intro x hx
    simp only [List.map_cons,List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact pubOKFSound valid fire pre t h.1
    · exact pubOKFAllSound valid fire pre ts h.2 x hx
theorem pubOKFHeadSound (valid : ex.Valid T.sig T.protocolAndDeductionRules) (fire : Execution.Fired T ex i r σ)
    (pre : ∀ p ∈ r.premises, safeF ex nm am (p.inst E σ)) : (args : List TheoryTerm) → pubOKFHead r args = true →
    ∀ x ∈ (args.map (fun a => view ex nm am (cls (a.inst σ)))).head?, Pub goodF x
  | [], _ => by simp
  | t :: _, h => by
    simp only [List.map_cons,List.head?_cons,Option.mem_def,Option.some.injEq]
    rintro x rfl
    exact pubOKFSound valid fire pre t h
end

include valid fire hr pre in
theorem stepF : ∀ p ∈ r.conclusions ++ r.actions, safeF ex nm am (p.inst E σ) := by
  have ok := List.all_eq_true.mp checkedF r hr
  simp only [ruleOKF,Bool.or_eq_true,Bool.and_eq_true,List.all_eq_true] at ok
  rcases ok with (vac | blk) | ⟨⟨pubs,kds⟩,sks⟩
  · exact (Network.neverFires valid fire vac).elim
  · exact (Columns.neverFires valid fire blk).elim
  intro p hp
  refine ⟨?_,?_,?_⟩
  · intro x hx
    rw [Exposure.select_inst] at hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
    exact pubOKFSound valid fire pre t (pubs t (List.mem_flatMap.mpr ⟨p,hp,ht⟩))
  · intro x hx
    rw [Exposure.select_inst] at hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
    exact kdTermSound pre (kds t (List.mem_flatMap.mpr ⟨p,hp,ht⟩))
  · intro x hx
    rw [Exposure.select_inst] at hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
    exact skTermSound fire hr pre (sks t (List.mem_flatMap.mpr ⟨p,hp,ht⟩))

end Soundness

/-! The invariant and its consequences. -/

section Invariant
variable {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (nm am : FV → Bool)

include valid in
theorem premiseF {i : Nat} {r : Rule} {σ : GSubst FV PV} (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm)
    (hp : p ∈ r.premises) : safeF ex nm am (p.inst E σ) :=
  fire.premise_invariant valid (safeF ex nm am) (fun f hr pre => stepF valid f hr pre) p hp

include valid in
/-- Everything the network knows carries no weight and no mark. -/
theorem known {x : Q} {t : Rat} (seen : ex.trace.actionOccursAt (row "K" [x]) t) : Pub goodF (view ex nm am x) :=
  (Execution.valid_action_invariant valid (safeF ex nm am) (fun f hr pre => stepF valid f hr pre) seen).1 x (by
    have : pubColsF.lookup "K" = some [0] := rfl
    simp [Exposure.select,this])

end Invariant

end BLE_SC_JW_NC_PE_OOB.Secrecy
