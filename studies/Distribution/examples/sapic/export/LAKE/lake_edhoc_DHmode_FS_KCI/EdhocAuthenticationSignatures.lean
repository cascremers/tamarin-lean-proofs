import Distribution.examples.sapic.export.LAKE.lake_edhoc_DHmode_FS_KCI.EdhocAuthenticationKeys

namespace edhoc.Authentication
open Tamarin.Semantics ConstructorOccurrence
open Classical
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

abbrev verifyNo (resp : Bool) := if resp then 32 else 82
abbrev signedNo (resp : Bool) := if resp then 75 else 35
abbrev signerPub (resp : Bool) := if resp then "pkR.1" else "pkI.1"
abbrev sigVar (resp : Bool) := mv (if resp then "signed.1" else "Signed3.2")
def sub (t : TheoryTerm) (i : Nat) := match t with | .app _ xs => xs.getD i (.pub "") | _ => .pub ""
abbrev wanted (resp : Bool) := sub (eventArg (verifyNo resp) 0) 1
abbrev signedArgs (resp : Bool) := (sites signer (signedNo resp)).getD 0 []
abbrev signedData (resp : Bool) := (signedArgs resp).getD 0 (.pub "")

theorem verifyOK (g : SignatureGuard E) : (verification signer g).Respects E := by
  intro e he σ
  apply Prod.ext
  · rw [verification_fst,verification_fst]; exact constructorOK _ (.inl rfl) _ e he σ
  · repeat' first | exact (List.not_mem_nil he).elim | obtain rfl | he := List.mem_cons.mp he
    all_goals first | rfl | exact funext (fun p => (Bool.xor_assoc ..).symm) | exact funext (fun p => Bool.xor_comm ..) |
      exact funext (fun p => Bool.xor_self ..) | exact funext (fun p => Bool.xor_false ..) | exact funext (fun p => Bool.not_or_self ..)

abbrev matchPair (m k : C) : SignatureGuard E := fun x y => decide (x=m ∧ y=k)
theorem signedFields {m k : C} {a b : TheoryTerm} {σ : GS} (hit : value signer
    (signingGuard (matchPair m k)) σ (.application [a,b]) ≠ Exposure.clear) :
    Q (a.inst σ) = m ∧ Q (pk (b.inst σ)) = k := by
  by_cases eq : Q (a.inst σ) = m ∧ MsgE.applySym "pk" [Q (b.inst σ)] = k
  · exact ⟨eq.1,(Msg.cls_app (E := E) "pk" [b.inst σ]).trans eq.2⟩
  · exact (hit (funext fun _ => decide_eq_false eq)).elim

theorem signedBefore {ex i σ bound k} (resp : Bool) (valid : Valid ex) (fire : Fire ex i (ruleAt (verifyNo resp)) σ)
    (adm : deep.IsAdmissibleTrace ex.trace) (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig)
    (issuedKey : Issued ex resp (Q k)) (peer : Q (V σ (signerPub resp)) = Q (pk k)) (before : i ≤ bound)
    (quiet : ¬ Compromised ex bound (Q (pk k))) :
    ∃ j τ, j < i ∧ Fire ex j (ruleAt (signedNo resp)) τ ∧
      Q ((signedData resp).inst τ) = Q ((wanted resp).inst σ) ∧ Q (pk (τ (cred resp))) = Q (pk k) := by
  let m := (wanted resp).inst σ
  let g := matchPair (Q m) (Q (pk k))
  let p := arg0 (verifyNo resp)
  have check : Q (.app "verify" [σ (sigVar resp),m,V σ (signerPub resp)]) = Q (.app "true" []) := by
    have eq := restrictedEquality (verifyNo resp) (by cases resp <;> decide) valid fire adm θ sorts
    cases resp <;> exact eq
  have marked := markedOfVerification signer g (verifyOK g) check (decide_eq_true ⟨rfl,peer⟩)
  have dirty := dirtyMarkedVariable (constructorOK signer (.inl rfl) _) columns (p := p) (σ := σ) (t := .var (sigVar resp))
    (by cases resp <;> decide +kernel) (by cases resp <;> decide +kernel) marked
  obtain ⟨ep,found,τ,j,lt,made,hit⟩ := earlier signer _ _ columns valid fire p (by cases resp <;> exact .head _) dirty
  change ep ∈ [originSite signer 35 0,originSite signer 75 0,originSite signer 125 0] at found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl|rfl|rfl
  · have fields := signedFields (m := Q m) (k := Q (pk k)) (σ := τ) hit
    cases resp
    · exact ⟨j,τ,lt,made,fields⟩
    · have h := pkInjective fields.2
      exact (distinct valid issuedKey (h ▸ issued false valid made (arg0 35) (.head _) _ rfl)).elim
  · have fields := signedFields (m := Q m) (k := Q (pk k)) (σ := τ) hit
    cases resp
    · have h := pkInjective fields.2
      exact (distinct valid (h ▸ issued true valid made (arg0 75) (.head _) _ rfl) issuedKey).elim
    · exact ⟨j,τ,lt,made,fields⟩
  · have fields := signedFields (m := Q m) (k := Q (pk k)) (σ := τ) hit
    have key : Q (V τ "x2") = Q k := pkInjective fields.2
    apply False.elim
    apply hidden resp valid issuedKey quiet made (by omega) ((ruleAt 125).premises.getD 1 noFact) (.tail _ (.head _))
    change (⟨"K",true,[Q (V τ "x2")]⟩ : GFact FV PV E) = _
    rw [key]

end
end edhoc.Authentication
