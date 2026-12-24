import TamarinDyLean.ProtocolProofs.GroundBindings
import External.mpinspector_gcp.gcptamarin.Credentials
import TamarinDyLean.ProtocolProofs.SignatureExecution
import TamarinDyLean.ProtocolProofs.VerifiedSignature
import TamarinDyLean.ProtocolProofs.FreeConstructors
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace GCPIOT.Tokens
open Tamarin.Semantics GroundExecution Credentials SignatureOccurrence
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private theorem eqs : ∀ e ∈ E, e ∈ Exposure.equations ++ [T.sig.rules[5],T.sig.rules[6],T.sig.rules[7]] := by decide +kernel

theorem tokenOK (mark : Marker E) : (model mark).Respects E := by
  intro e he σ
  rcases List.mem_append.mp (eqs e he) with std | extra
  · exact respects_standard mark he std σ
  · apply Prod.ext
    · rw [payload,payload]
      exact Msg.cls_eq_iff.mpr (.inst he σ)
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at extra
      rcases extra with rfl | rfl | rfl
      all_goals first | rfl | funext p; exact Bool.false_xor ..

private theorem verifyOK (guard : Marker E) : (verification guard).Respects E := by
  intro e he σ
  rcases List.mem_append.mp (eqs e he) with std | extra
  · exact verification_respects_standard guard he std σ
  · apply Prod.ext
    · rw [verification_fst,verification_fst]
      exact tokenOK _ e he σ
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at extra
      rcases extra with rfl | rfl | rfl
      all_goals first
        | rfl
        | funext p
          change (!_ || Bool.xor _ false) = true
          rw [Bool.xor_false]
          exact Bool.not_or_self ..

theorem marked (guard : Marker E) (s m k : M)
    (checked : cls (.app "jwt_verify" [s,m,k]) = cls (.app "true" []))
    (selected : guard (cls m) (cls k) = true) : ((model (byPublicKey guard)).eval s).2 [] = true := by
  have eq := congrFun (congrArg Prod.snd ((verification guard).sound (verifyOK guard) (Msg.cls_eq_iff.mp checked))) []
  change (!(guard ((verification guard).eval m).1.1 ((verification guard).eval k).1.1) ||
    ((verification guard).eval s).1.2 []) = true at eq
  simpa only [verification_fst,payload,selected,Bool.not_true,Bool.false_or] using eq

abbrev srv (σ : GSubst FV PV) := σ ⟨"Server",.pub⟩
abbrev project (σ : GSubst FV PV) := σ ⟨"projectId",.pub⟩
abbrev data (σ : GSubst FV PV) := pair (lit "time") (project σ)
abbrev password (σ : GSubst FV PV) := σ ⟨"password",.msg⟩
abbrev verifier (σ : GSubst FV PV) := σ ⟨"pkDev",.msg⟩
abbrev pubKey (k : M) : M := .app "pk" [k]
abbrev clientId (σ : GSubst FV PV) := pair (project σ) (pair (σ ⟨"region",.pub⟩) (pair (σ ⟨"registryId",.pub⟩) (device σ)))
abbrev credentials (σ : GSubst FV PV) := pair (format σ) (pair (secret σ) (pubKey (secret σ)))

private theorem checked {tr : Trace FV PV E} (adm : T.IsAdmissibleTrace tr)
    {t σ} (fire : FiringAt T tr t R[7] σ) :
    cls (.app "jwt_verify" [password σ,data σ,verifier σ]) = cls (.app "true" []) := by
  let b : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨b.subst,fun _ => 0⟩
  have eq := adm.2 Equality.deep (List.getElem_mem (l := T.restrictions) (n := 0) (by decide)) θ b.sorted
  exact Msg.cls_eq_iff.mpr (eq _ (T.built_term (by intro h; contradiction) fire.sorted R[7].actions[0].args[0] (by decide))
    _ (T.built_term (by intro h; contradiction) fire.sorted R[7].actions[0].args[1] (by decide))
    t (fire.action R[7].actions[0] (List.getElem_mem ..)))

abbrev candidates := obligations rules

theorem origin {ex : Execution FV PV E} (adm : T.IsAdmissibleTrace ex.trace)
    (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ} (fire : Execution.Fired T ex i R[7] σ) :
    ∃ ep ∈ candidates, ∃ τ j, j < i ∧ Execution.Fired T ex j ep.1 τ ∧
      value (byPublicKey (exactPair (cls (data σ)) (cls (verifier σ)))) τ ep.2 ≠ Exposure.clear := by
  classical
  let guard := exactPair (cls (data σ)) (cls (verifier σ))
  have signature := marked guard _ _ _ (checked adm (fire.firingAt valid)) (by simp [guard,exactPair])
  apply earlierIn _ (tokenOK _) valid fire R[7].premises[2] (List.getElem_mem ..)
  intro clean
  have clear := visible_clear (tokenOK (byPublicKey guard)) σ (p := R[7].premises[2])
    (t := R[7].premises[2].args[0]) (s := .variable ⟨"password",.msg⟩) (List.getElem_mem ..) (by decide +kernel) clean
  exact Bool.noConfusion (signature.symm.trans (congrFun clear []))

theorem tokenMatches {m k : Credentials.Q} {τ : GSubst FV PV} {v w : TheoryTerm}
    (hit : value (byPublicKey (exactPair m k)) τ (.token v w) ≠ Exposure.clear) :
    cls (v.inst τ) = m ∧ cls (pubKey (w.inst τ)) = k := by
  classical
  apply Classical.byContradiction
  intro h
  apply hit
  funext p
  cases p with
  | nil =>
    change decide (_ ∧ MsgE.applySym "pk" [_] = k) = false
    apply decide_eq_false
    exact fun ⟨msg,key⟩ => h ⟨msg,(Msg.cls_app (E := E) "pk" [w.inst τ]).trans key⟩
  | cons => rfl

end GCPIOT.Tokens
