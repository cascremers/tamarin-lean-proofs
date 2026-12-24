import External.Shared.Visa.MasterKey
import TamarinDyLean.ProtocolProofs.TaggedMessage

namespace CorpusLarge.Visa
open Tamarin.Semantics GroundExecution ConstructorOccurrence Exposure
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192

def observe (name : String) : Pattern := { name, recoverXor := true }
private def basis := Signature.pairing.rules ++ Signature.signing.rules ++ Signature.asymmetricEncryption.rules ++ acEqs "xor" ++ xorRewriteRules

theorem cryptoLaws (m : Variant) (name : String) (allowed : name ∈ ["f","MAC","sign","h"]) (g : Guard m.E) :
    (model (observe name) g).Respects m.E := by
  intro e he σ
  apply Prod.ext
  · rw [payload,payload]
    exact Msg.cls_eq_iff.mpr (.inst he σ)
  · have all : ∀ a ∈ m.E, a ∈ basis := by cases m <;> decide +kernel
    have mem := all e he
    simp only [basis,List.mem_append,Signature.pairing,Signature.signing,Signature.asymmetricEncryption,
      acEqs,xorRewriteRules,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed
    rcases allowed with rfl | rfl | rfl | rfl <;> rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | rfl
      | funext p; exact (Bool.xor_assoc ..).symm
      | funext p; exact Bool.xor_comm ..
      | funext p; exact Bool.xor_false ..
      | funext p; exact Bool.xor_self ..

abbrev call (name : String) (a b : Message) : Message := .app name [a,b]
abbrev ks := call "f"

theorem fFields (m : Variant) {a b c d : Message} (h : m.cls (ks a b) = m.cls (ks c d)) :
    m.cls a = m.cls c ∧ m.cls b = m.cls d := by
  have eq := application_fields (observe "f") [a,b] [c,d] (cryptoLaws m _ (by decide) _) h
  exact ⟨Option.some.inj (col eq 0),Option.some.inj (col eq 1)⟩

theorem parts (m : Variant) {a b c d : Message} (h : m.cls (pair a b) = m.cls (pair c d)) :
    m.cls a = m.cls c ∧ m.cls b = m.cls d := pairClassParts (by cases m <;> decide +kernel) (by cases m <;> decide +kernel) h

noncomputable def masterGuard (m : Variant) (k : m.Q) : Guard m.E := by
  classical
  exact fun xs => decide (xs[0]? = some k)

variable {m : Variant} {ex : m.Exe} (valid : ex.Valid m.T.sig m.T.protocolAndDeductionRules)

include valid in
private theorem shield {σ} (reg : Registration m ex σ) (quiet : Clean m ex (m.cls (fr σ "PAN"))) :
    Protected ex (observe "f") (masterGuard m (m.cls (fr σ "MK"))) (cryptoLaws m _ (by decide) _) (columns m) := by
  classical
  apply protect valid
  intro ep he j τ fire
  cases m <;> first
    | change ep ∈ [((rules .mobile)[50],.application [.var ⟨"x1",.msg⟩,.var ⟨"x2",.msg⟩])] at he
    | change ep ∈ [((rules .dda)[77],.application [.var ⟨"x1",.msg⟩,.var ⟨"x2",.msg⟩])] at he
  all_goals
    obtain rfl := List.mem_singleton.mp he
    funext p
    apply decide_eq_false
    intro eq
  · exact masterPrivate valid reg quiet fire (rules .mobile)[50].premises[0] (List.getElem_mem ..) rfl eq
  · exact masterPrivate valid reg quiet fire (rules .dda)[77].premises[0] (List.getElem_mem ..) rfl eq

def sources (m : Variant) := (obligations (observe "MAC") (columns m) (rules m)).filter fun ep =>
  !(checkedInputs (fromPremises (observe "f") (columns m)) 0 ep.1 ep.2)

include valid in
theorem cryptogramOrigin {σ} (reg : Registration m ex σ) (quiet : Clean m ex (m.cls (fr σ "PAN")))
    (k atc body : Message) (key : m.cls k = m.cls (fr σ "MK")) {i r τ} (fire : Execution.Fired m.T ex i r τ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    (dirty : ¬ Clear (exactArgs [m.cls (ks k atc),m.cls body]) (cryptoLaws m "MAC" (by decide) _) (columns m) (p.inst m.E τ)) :
    ∃ ep ∈ sources m, ∃ ρ j, j < i ∧ Execution.Fired m.T ex j ep.1 ρ ∧
      value (observe "MAC") (exactArgs [m.cls (ks k atc),m.cls body]) ρ ep.2 ≠ clear := by
  classical
  let L := baseLayer (shield valid reg quiet)
  apply L.origin valid (observe "MAC") (columns m) _ (cryptoLaws m _ (by decide) _) 0 [] _ fire p mem dirty
  change ((model (observe "f") (masterGuard m (m.cls (fr σ "MK")))).eval (.app (observe "f").name [k,atc])).2 [] = true
  rw [observedApplication (observe "f") _ _]
  exact decide_eq_true (congrArg some key)

end CorpusLarge.Visa
