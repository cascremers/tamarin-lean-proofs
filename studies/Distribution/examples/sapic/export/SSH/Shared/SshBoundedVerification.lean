import Distribution.examples.sapic.export.SSH.Shared.SshBoundedAlgebra

namespace SSH.Bounded
open Tamarin.Semantics Exposure
open Classical
noncomputable section
set_option maxHeartbeats 15000000

abbrev signatureOf (m k : M) : M := .app "sign_u" [m,k]
def verifies (s m k : C) := ∃ x y : M, s = Q (signatureOf x y) ∧ m = Q x ∧ k = Q (pk y)

def truth : EquationModel FV PV (C × Bits) :=
  ⟨fun n => (Q (.fresh n),clear),fun x => (Q (.pub x),clear),fun f xs =>
    (MsgE.applySym f (xs.map Prod.fst),
      match f.text,xs with
      | "true",[] | "ishash",_ | "isnest",_ | "issign",_ => fun _ => true
      | "verify",[s,m,k] => fun _ => decide (verifies s.1 m.1 k.1)
      | _,_ => (operation f).run (xs.map Prod.snd))⟩

theorem original (x : M) : (truth.eval x).1 = Q x := by
  induction x using Msg.ind with
  | hfresh => rfl
  | hpub => rfl
  | happ f xs ih =>
    change _ = Msg.cls E (.app f xs)
    rw [Msg.cls_app]
    change MsgE.applySym f ((truth.evalList xs).map Prod.fst) = _
    rw [EquationModel.evalList_eq_map,List.map_map]
    exact congrArg (MsgE.applySym f) (List.map_congr_left ih)

theorem truthSound : truth.Respects E := by
  intro e he σ
  apply Prod.ext
  · rw [original,original]; exact Msg.cls_eq_iff.mpr (.inst he σ)
  · repeat' first | exact (List.not_mem_nil he).elim | obtain rfl | he := List.mem_cons.mp he
    all_goals first
      | rfl
      | exact funext (fun p => (Bool.xor_assoc ..).symm)
      | exact funext (fun p => Bool.xor_comm ..)
      | exact funext (fun p => Bool.xor_self ..)
      | exact funext (fun p => Bool.xor_false ..)
      | funext p
        change decide (verifies (truth.eval (signatureOf _ _)).1 (truth.eval _).1 (truth.eval (pk _)).1) = true
        rw [original,original,original]
        exact decide_eq_true ⟨_,_,rfl,rfl,rfl⟩

theorem verified {s m k : M} (eq : Q (.app "verify" [s,m,k]) = Q (.app "true" [])) : verifies (Q s) (Q m) (Q k) := by
  have yes := congrFun (congrArg Prod.snd (truth.sound truthSound (Msg.cls_eq_iff.mp eq))) []
  change decide (verifies (truth.eval s).1 (truth.eval m).1 (truth.eval k).1) = true at yes
  simpa only [original,decide_eq_true_eq] using yes

theorem signFields {m k m' k' : M} (eq : Q (signatureOf m k) = Q (signatureOf m' k')) :
    Q m = Q m' ∧ Q k = Q k' := by
  have same := ConstructorOccurrence.application_fields signer [m,k] [m',k'] (constructorOK _ (.inl rfl) _) eq
  exact ⟨(List.cons.inj same).1,(List.cons.inj (List.cons.inj same).2).1⟩

theorem verifies.unique {s m k m' k' : C} (first : verifies s m k) (second : verifies s m' k') :
    m = m' ∧ k = k' := by
  obtain ⟨x,y,rfl,rfl,rfl⟩ := first
  obtain ⟨u,v,eq,rfl,rfl⟩ := second
  obtain ⟨mh,kh⟩ := signFields eq
  exact ⟨mh,by change Msg.cls E (.app "pk" [y]) = Msg.cls E (.app "pk" [v]); rw [Msg.cls_app,Msg.cls_app]; simp only [List.map_cons,List.map_nil,kh]⟩

end
end SSH.Bounded
