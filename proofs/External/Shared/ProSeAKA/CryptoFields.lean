import External.Shared.ProSeAKA.SubscriberKeys
import TamarinDyLean.ProtocolProofs.ConstructorFields

namespace CorpusLarge.Prose
open Tamarin.Semantics ConstructorOccurrence
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

abbrev observe (name : String) : Pattern := { name, recoverXor := true }
private def basis := Signature.pairing.rules ++ Signature.symmetricEncryption.rules ++
  Signature.asymmetricEncryption.rules ++ acEqs "union" ++ acEqs "xor" ++ xorRewriteRules

theorem cryptoLawsWithPk (m : Variant) (name : String) (allowed : name ∈ ["pk","f1","f2","f3","KDF","Int","f1_star"])
    (guard : Guard m.equations) : (model (observe name) guard).Respects m.equations := by
  intro e he σ
  apply Prod.ext
  · rw [payload,payload]
    exact Msg.cls_eq_iff.mpr (.inst he σ)
  · have all : ∀ a ∈ m.equations, a ∈ basis := by cases m <;> decide +kernel
    have mem := all e he
    simp only [basis,List.mem_append,Signature.pairing,Signature.symmetricEncryption,
      Signature.asymmetricEncryption,acEqs,xorRewriteRules,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed
    rcases allowed with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | rfl
      | funext p; exact (Bool.xor_assoc ..).symm
      | funext p; exact Bool.xor_comm ..
      | funext p; exact Bool.xor_false ..
      | funext p; exact Bool.xor_self ..
      | funext p; exact (Bool.or_assoc ..).symm
      | funext p; exact Bool.or_comm ..

theorem cryptoLaws (m : Variant) (name : String) (allowed : name ∈ ["f1","f2","f3","KDF","Int","f1_star"])
    (guard : Guard m.equations) : (model (observe name) guard).Respects m.equations :=
  cryptoLawsWithPk m name (List.mem_cons_of_mem _ allowed) guard

theorem binaryFields (m : Variant) {name : String} (allowed : name ∈ ["f1","f2","f3","KDF","Int","f1_star"])
    {a b c d : M} (h : m.cls (.app name [a,b]) = m.cls (.app name [c,d])) : m.cls a = m.cls c ∧ m.cls b = m.cls d := by
  have eq := application_fields (observe name) [a,b] [c,d] (cryptoLaws m _ allowed _) h
  exact ⟨Option.some.inj (col eq 0),Option.some.inj (col eq 1)⟩

theorem sameRegistration {m : Variant} {ex : m.Exe} (valid : ex.Valid m.theory.sig m.theory.protocolAndDeductionRules)
    {i j σ τ} (one : Execution.Fired m.theory ex i register σ) (two : Execution.Fired m.theory ex j register τ)
    (key : m.cls (fr σ "k") = m.cls (fr τ "k")) : m.cls (fr σ "supi") = m.cls (fr τ "supi") ∧
      m.cls (fr σ "idHN") = m.cls (fr τ "idHN") := by
  have clean : m.theory.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true := by cases m <;> decide +kernel
  have both := one.sameAllocation two valid clean key (List.getElem_mem (n := 1) (by change 1 < 5; decide)) (List.getElem_mem (n := 1) (by change 1 < 5; decide))
  constructor
  · have eq := congrArg (fun g : GroundRuleInstance FV PV m.equations => g.actions[0]?.bind fun (a : GFact FV PV m.equations) => a.args[0]?) both
    change some (m.cls (fr σ "supi")) = some (m.cls (fr τ "supi")) at eq
    exact Option.some.inj eq
  · have eq := congrArg (fun g : GroundRuleInstance FV PV m.equations => g.actions[0]?.bind fun (a : GFact FV PV m.equations) => a.args[1]?) both
    change some (m.cls (fr σ "idHN")) = some (m.cls (fr τ "idHN")) at eq
    exact Option.some.inj eq

end CorpusLarge.Prose
