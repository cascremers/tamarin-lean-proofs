import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.LongTerm
import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.IoptionsTranscriptType
import TamarinDyLean.ProtocolProofs.VerifiedSignature
import TamarinDyLean.ProtocolProofs.FreeMessages

namespace composition_spdm_fix.Signatures
open Tamarin.Semantics GroundExecution Options Credential SignatureOccurrence
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

abbrev pair (x y : Message) : Message := .app "pair" [x,y]
abbrev hash (x : Message) : Message := .app "h" [x]
abbrev signed (x k : Message) : Message := .app "sign" [hash x,k]
abbrev block (v : Message) (label : String) (c rest : Message) :=
  pair v (pair (.pub label.toUTF8) (pair c rest))

/-- Detect a multiset at the root, while respecting the equations for
pairing, encryption, multiplication and exponentiation. -/
private def isBag : EquationModel FV PV Exposure.Bits :=
  ⟨fun _ => Exposure.clear,fun _ => Exposure.clear,fun f xs =>
    if f.text == "union" then fun _ => true else (Exposure.operation f).run xs⟩

open Exposure in
private theorem bagLaw : isBag.Respects E := by
  intro e he σ
  have allowed : ∀ a ∈ E, a ∈ equations := by decide +kernel
  have mem := allowed e he
  simp only [equations,List.mem_append,Signature.pairing,Signature.symmetricEncryption,
    Signature.asymmetricEncryption,Signature.signing,Signature.revealingSigning,acEqs,
    dhRewriteRules,dhIdentities,dhCompletionRules,xorRewriteRules,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | rfl
    | funext p; change Bool.xor (Bool.xor _ _) _ = _; exact Exposure.bitCancelRight ..
    | funext p; change Bool.xor _ (Bool.xor _ _) = _; exact Exposure.bitCancelLeft ..
    | funext p; change Bool.xor (Bool.xor _ _) (Bool.xor _ _) = Bool.xor _ _; exact Exposure.bitCancelMiddle ..
    | funext p
      change (_ || (_ || _)) = ((_ || _) || _)
      exact (Bool.or_assoc ..).symm
    | funext p
      change (_ || _) = (_ || _)
      exact Bool.or_comm ..
    | funext p
      change xor _ (xor _ _) = xor (xor _ _) _
      exact (Bool.xor_assoc ..).symm
    | funext p
      change xor _ _ = xor _ _
      exact Bool.xor_comm ..
    | funext p
      change xor _ false = _
      exact Bool.xor_false ..
    | funext p
      change xor _ _ = false
      exact Bool.xor_self ..

theorem hash_ne_union (x a b : Message) : cls (hash x) ≠ cls (.app "union" [a,b]) := by
  intro eq
  have bit := congrFun (isBag.sound bagLaw (Msg.cls_eq_iff.mp eq)) []
  exact Bool.noConfusion (show false = true from bit)

private theorem parts {a b c d} (eq : cls (pair a b) = cls (pair c d)) :
    cls a = cls c ∧ cls b = cls d := pairClassParts (by decide +kernel) (by decide +kernel) eq

private theorem typeTag {v w c d x y : Message} {a b : String}
    (eq : cls (hash (block v a c x)) = cls (hash (block w b d y))) : a = b := by
  have tag := (parts (parts (hash_injective (by decide +kernel) eq)).2).1
  exact String.toByteArray_inj.mp (Term.pub.inj
    (TamarinDyLean.freeMessage_injective Transcripts.laws.ok (by decide) rfl rfl tag))

private theorem notFinish {v w c d x y z : Message} {label : String}
    (shape : ∀ a, cls (hash a) ≠ cls y)
    (eq : cls (hash (pair v (pair z (pair c (hash x))))) = cls (hash (block w label d y))) : False :=
  shape x (parts (parts (parts (hash_injective (by decide +kernel) eq)).2).2).2

def argument (t : TheoryTerm) (i : Nat) : TheoryTerm := match t with
  | .app _ xs => xs[i]?.getD (.pub "")
  | _ => .pub ""

def tail : Nat → TheoryTerm → TheoryTerm
  | 0,t => t
  | n+1,t => tail n (argument t 1)

abbrev exchangeBody (message : TheoryTerm) := argument (argument (argument (tail 6 message) 0) 0) 0
abbrev bodyFrom (r : Nat) := exchangeBody (((R[r]?.bind (·.conclusions[1]?)).bind (·.args[0]?)).getD (.pub ""))

private def atBody (wanted : Option Credential.Q) (actual : Credential.Q) (event : Prop) : Prop :=
  match wanted with
  | none => event
  | some body => event ∧ actual = body

def Source (ex : Exe) (i : Nat) (k : Credential.Q) (label : String) (sig : Credential.Q) (body : Option Credential.Q := none) :=
  ∃ (τ : GSubst FV PV) (j : Nat), j < i ∧ cls (τ ⟨"ltkR",.fresh⟩) = k ∧
    ((label = "Responder_Signing" ∧ Execution.Fired T ex j R[22] τ) ∨
     (label = "Measurement_Signing" ∧ Execution.Fired T ex j R[25] τ ∧
        cls (R[25].actions[4].args[4].inst τ) = sig) ∨
     (label = "Key_Exchange_Resp_Signing" ∧
        (atBody body (cls ((bodyFrom 32).inst τ)) (Execution.Fired T ex j R[32] τ) ∨
         atBody body (cls ((bodyFrom 55).inst τ)) (Execution.Fired T ex j R[55] τ))))

private abbrev sites := obligations Credential.rules
private theorem classify {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i j ep τ} {v c rest key : Message} {label : String}
    (secure : Protected ex.trace (cls key))
    (shape : ∀ a, cls (hash a) ≠ cls rest)
    (member : ep ∈ sites) (lt : j < i) (fire : Execution.Fired T ex j ep.1 τ)
    (hit : value (exactPair (cls (hash (block v label c rest))) (cls key)) τ ep.2 ≠ Exposure.clear)
    (precise : Bool) :
    Source ex i (cls key) label (cls (signed (block v label c rest) key)) (if precise then some (cls (block v label c rest)) else none) := by
  change ep ∈ [sites[0],sites[0],sites[2],sites[3],sites[4],sites[5],sites[5],
    sites[7],sites[7],sites[9],sites[9],sites[11],sites[11],sites[13]] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hash_ne_pair (by decide +kernel) _ _ _ (exact_hit hit).1.symm).elim
  · exact (hash_ne_pair (by decide +kernel) _ _ _ (exact_hit hit).1.symm).elim
  · exact ⟨τ,j,lt,(exact_hit hit).2,Or.inl ⟨(typeTag (a := "Responder_Signing") (exact_hit hit).1).symm,fire⟩⟩
  · refine ⟨τ,j,lt,(exact_hit hit).2,Or.inr (Or.inl
      ⟨(typeTag (a := "Measurement_Signing") (exact_hit hit).1).symm,fire,?_⟩)⟩
    have partsEq := exact_hit hit
    change cls (.app "sign" [_,_]) = _
    exact (Msg.cls_app ..).trans ((congrArg (MsgE.applySym "sign")
      (show [_ , _] = [_,_] from congr (congrArg List.cons partsEq.1) (congrArg (fun x => [x]) partsEq.2))).trans (Msg.cls_app "sign" [hash (block v label c rest),key]).symm)
  · refine ⟨τ,j,lt,(exact_hit hit).2,Or.inr (Or.inr
      ⟨(typeTag (a := "Key_Exchange_Resp_Signing") (exact_hit hit).1).symm,Or.inl ?_⟩)⟩
    cases precise with
    | false => exact fire
    | true => exact ⟨fire,hash_injective (by decide +kernel) (exact_hit hit).1⟩
  · exact (notFinish shape (exact_hit hit).1).elim
  · refine ⟨τ,j,lt,(exact_hit hit).2,Or.inr (Or.inr
      ⟨(typeTag (a := "Key_Exchange_Resp_Signing") (exact_hit hit).1).symm,Or.inr ?_⟩)⟩
    cases precise with
    | false => exact fire
    | true => exact ⟨fire,hash_injective (by decide +kernel) (exact_hit hit).1⟩
  · exact (notFinish shape (exact_hit hit).1).elim
  · exact (secure (fire.firingAt valid) (exact_hit hit).2).elim

theorem eqEvent {tr : Trace FV PV E} {t : Rat} (adm : T.IsAdmissibleTrace tr) {r σ} (fire : FiringAt T tr t r σ)
    (a : Fact TheoryTerm) (mem : a ∈ r.actions) (x y : TheoryTerm)
    (hx : x.declared T.sig = true) (hy : y.declared T.sig = true)
    (shape : a = ⟨"Eq",false,[x,y]⟩) : cls (x.inst σ) = cls (y.inst σ) := by
  let b : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨b.subst,fun _ => 0⟩
  have eq := adm.2 equality.deep (List.getElem_mem (l := T.restrictions) (n := 9) (by decide)) θ b.sorted
  have seen := fire.action a mem
  rw [shape] at seen
  exact Msg.cls_eq_iff.mpr (eq _ (T.built_term (by intro h; contradiction) fire.sorted x hx)
    _ (T.built_term (by intro h; contradiction) fire.sorted y hy) t seen)

theorem validInput {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i r σ} (step : Execution.Fired T ex i r σ)
    (p : Fact TheoryTerm) (mem : p ∈ r.premises) (arg : TheoryTerm) (field : arg ∈ p.args)
    (body signer : Var)
    (visible : .signature (.app "h" [.var body]) (.var signer) ∈ (SignatureOccurrence.encode arg).fields)
    (publicKey key : Message) (label : String)
    (secure : Protected ex.trace (cls key))
    (publicEq : cls publicKey = cls (.app "pk" [key]))
    (crypto : cls (.app "verify" [signed (σ body) (σ signer),hash (σ body),publicKey]) = cls (.app "true" []))
    {v c rest : Message} (transcript : cls (σ body) = cls (block v label c rest))
    (shape : ∀ a, cls (hash a) ≠ cls rest) (precise : Bool := false) :
    Source ex i (cls key) label (cls (signed (σ body) (σ signer))) (if precise then some (cls (σ body)) else none) := by
  have check := (signed_fields (E := E) (by decide +kernel) (hash (σ body))
    (σ signer) (hash (σ body)) publicKey crypto).2
  have signerEq : cls (σ signer) = cls key := publicKey_injective (by decide +kernel) (check.trans publicEq)
  have hashed : cls (hash (σ body)) = cls (hash (block v label c rest)) :=
    Msg.cls_eq_iff.mpr (EqE.cong "h" [] [] (Msg.cls_eq_iff.mp transcript))
  let mark := exactPair (cls (hash (block v label c rest))) (cls key)
  have ok := SignatureOccurrence.respects mark (by decide +kernel)
  have hit : mark (cls (hash (σ body))) (cls (σ signer)) = true := by
    classical
    rw [hashed,signerEq]
    simp [mark,exactPair]
  obtain ⟨ep,hm,τ,t,lt,hf,found⟩ := earlierIn mark ok valid step p mem (dirty_signature ok σ field visible hit)
  have result := classify valid (key := key) secure shape hm lt hf found precise
  have sigEq : cls (signed (σ body) (σ signer)) = cls (signed (block v label c rest) key) := by
    exact (Msg.cls_app "sign" [hash (σ body),σ signer]).trans
      ((congrArg (MsgE.applySym "sign") (show [_,_] = [_,_] from
        congr (congrArg List.cons hashed) (congrArg (fun x => [x]) signerEq))).trans
        (Msg.cls_app "sign" [hash (block v label c rest),key]).symm)
  rw [sigEq,transcript]
  exact result

end composition_spdm_fix.Signatures
