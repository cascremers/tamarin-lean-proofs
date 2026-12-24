import Distribution.examples.idbased.Shared.IdBasedIBS4Protocol

namespace BP_IBS_4.Signature
open Tamarin.Semantics Exposure
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
noncomputable section

def Signed (ex : Exe) (id msg : C) :=
  (∃ i σ, Fire ex i R[8] σ ∧ cls (V σ "Ini") = id ∧ cls (smI (V σ "resp_share") (V σ "Resp")) = msg) ∨
  (∃ i σ, Fire ex i R[7] σ ∧ cls (V σ "Resp") = id ∧ cls (smR (V σ "ini_share") (share (F σ "b")) (V σ "Ini")) = msg)

abbrev NoUser (ex : Exe) (id : C) := ∀ t, ¬ ex.trace.actionOccursAt ⟨"Reveal",false,[cls (lit "ID_SIGN"),id]⟩ t
abbrev NoMaster (ex : Exe) := ∀ t, ¬ ex.trace.actionOccursAt ⟨"Reveal",false,[cls (lit "PKG"),cls (lit "SIGN")]⟩ t

def forAbsentSignature (ex : Exe) (ok : Valid ex) (id msg : C) (nu : NoUser ex id) (nm : NoMaster ex)
    (none : ¬ Signed ex id msg) : Context :=
  ⟨ex,ok,id,msg,nu,nm,fun {i σ} f a b => none (.inl ⟨i,σ,f,a,b⟩),fun {i σ} f a b => none (.inr ⟨i,σ,f,a,b⟩)⟩

theorem fields {a b x y : M} (h : cls (pair a b) = cls (pair x y)) : cls a = cls x ∧ cls b = cls y := by
  have fst (a b : M) : cls (.app "fst" [pair a b]) = cls a :=
    Msg.cls_eq_iff.mpr (EqE.inst (List.getElem_mem (l := E) (n := 0) (by decide)) (fun k => if k = 0 then a else b))
  have snd (a b : M) : cls (.app "snd" [pair a b]) = cls b :=
    Msg.cls_eq_iff.mpr (EqE.inst (List.getElem_mem (l := E) (n := 1) (by decide)) (fun k => if k = 0 then a else b))
  constructor
  · exact (fst a b).symm.trans ((TamarinDyLean.cls_app_congr "fst" [] _ _ (by simp only [List.map_cons,List.map_nil,h] :
        [pair a b].map cls = [pair x y].map cls)).trans (fst x y))
  · exact (snd a b).symm.trans ((TamarinDyLean.cls_app_congr "snd" [] _ _ (by simp only [List.map_cons,List.map_nil,h] :
        [pair a b].map cls = [pair x y].map cls)).trans (snd x y))

theorem rolesDistinct : cls (lit "Initiator") ≠ cls (lit "Responder") := by
  intro eq
  let w : Target := ⟨cls (lit ""),cls (lit ""),fun _ => false⟩
  have bad : false = true := congrArg (hint w) eq
  contradiction

abbrev iniEquality := (R[8].actions.find? (·.name == "Eq")).getD ⟨"",false,[]⟩

theorem verified8 {ex : Exe} (ok : Valid ex) (adm : deep.IsAdmissibleTrace ex.trace)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig) {i σ} (f : Fire ex i R[8] σ)
    (nu : NoUser ex (cls (V σ "Resp"))) (nm : NoMaster ex) :
    Signed ex (cls (V σ "Resp")) (cls (smR (V σ "ini_share") (V σ "resp_share") (V σ "Ini"))) := by
  classical
  apply Classical.byContradiction
  intro absent
  let c := forAbsentSignature ex ok _ _ nu nm absent
  have pre := Execution.Fired.premise_invariant (T := deep) ok (state c.w)
    (fun fire mem => preserves c mem fire) f
  have buffered := pre R[8].premises[1] (.tail _ (.head _))
  have key := pre R[8].premises[0] (.head _)
  have read : Safe c.w (cls (V σ "signature")) := (normalPair c.w _ _).mp ((normalPair c.w _ _).mp buffered).2 |>.2
  let check : M := .app "idverify" [(V σ "signature"),(smR (V σ "ini_share") (V σ "resp_share") (V σ "Ini")),.app "IBPub" [V σ "Resp",V σ "Sign_pk"]]
  have built := deep.built_term (by intro h; contradiction) f.sorted (iniEquality.args[1]?.getD (.pub "")) (by decide +kernel)
  have truth : Msg.Built deep.sig (.app "true" [] : M) := .app _ _ rfl (by simp)
  have seen := (f.firingAt ok).action iniEquality (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail))
  have equal : EqE E (.app "true" []) check :=
    adm.2 deep.restrictions[0] (List.getElem_mem ..) θ sorts _ truth _ built _ seen
  exact verify read rfl rfl key.2.1 equal

theorem verified9 {ex : Exe} (ok : Valid ex) (adm : deep.IsAdmissibleTrace ex.trace)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig) {i σ} (f : Fire ex i R[9] σ)
    (nu : NoUser ex (cls (V σ "Ini"))) (nm : NoMaster ex) :
    Signed ex (cls (V σ "Ini")) (cls (smI (V σ "resp_share") (V σ "Resp"))) := by
  classical
  apply Classical.byContradiction
  intro absent
  let c := forAbsentSignature ex ok _ _ nu nm absent
  have pre := Execution.Fired.premise_invariant (T := deep) ok (state c.w)
    (fun fire mem => preserves c mem fire) f
  have buffered := pre R[9].premises[1] (.tail _ (.head _))
  have key := pre R[9].premises[0] (.head _)
  have read : Safe c.w (cls (V σ "mIn")) := buffered
  let check : M := .app "idverify" [(V σ "mIn"),(smI (V σ "resp_share") (V σ "Resp")),.app "IBPub" [V σ "Ini",V σ "Sign_pk"]]
  have built := deep.built_term (by intro h; contradiction) f.sorted R[9].actions[0].args[1] (by decide +kernel)
  have truth : Msg.Built deep.sig (.app "true" [] : M) := .app _ _ rfl (by simp)
  have seen := (f.firingAt ok).action R[9].actions[0] (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail))
  have equal : EqE E (.app "true" []) check :=
    adm.2 deep.restrictions[0] (List.getElem_mem ..) θ sorts _ truth _ built _ seen
  exact verify read rfl rfl key equal

end
end BP_IBS_4.Signature
