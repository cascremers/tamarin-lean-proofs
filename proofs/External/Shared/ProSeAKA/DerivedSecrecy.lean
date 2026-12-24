import External.Shared.ProSeAKA.Derivation
import External.Shared.ProSeAKA.AgreementEvents

namespace CorpusLarge.Prose.Derivation
open Tamarin.Semantics ConstructorOccurrence Exposure TupleTags
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev call (name : String) (a b : M) : M := .app name [a,b]
abbrev cipherPair (k n : M) := pair (call "f3" k n) (call "f4" k n)
abbrev deriveKey := call "KDF"

variable {m : Variant} {ex : m.Exe} (C : Context m ex)

noncomputable abbrev bit (L : Layer m.theory ex) (x : m.Q) (path : List Bool := []) :=
  ((model L.symbol L.guard).onClass L.laws x).2 path

theorem Context.seedMarked (nonce info : M) :
    bit C.seed (m.cls (deriveKey (cipherPair (fr C.owner "k") nonce) info)) = true := by
  classical
  change ((model (observe "KDF") _).eval (deriveKey (cipherPair (fr C.owner "k") nonce) info)).2 [] = true
  rw [observedApplication (observe "KDF") _ _]
  change ((model (observe "f3") C.keyGuard).eval (call "f3" (fr C.owner "k") nonce)).2 [] = true
  rw [observedApplication (observe "f3") _ _]
  exact decide_eq_true rfl

theorem Context.cpMarked {ex : Variant.cp.Exe} (C : Context .cp ex) (nonce info purpose : M) :
    bit C.cpKeys (Variant.cp.cls (deriveKey (deriveKey (cipherPair (fr C.owner "k") nonce) info) purpose)) = true := by
  change ((model (observe "KDF") _).eval (deriveKey _ purpose)).2 [] = true
  rw [observedApplication (observe "KDF") _ _]
  exact C.seedMarked nonce info

theorem publicClear (valid : ex.Valid m.theory.sig m.theory.protocolAndDeductionRules) (L : Layer m.theory ex)
    (publicColumn : L.columns.lookup "K" = some [0]) {x : M} {t}
    (seen : ex.trace.actionOccursAt (row "K" [m.cls x]) t) : bit L (m.cls x) = false := by
  obtain ⟨ep,he,σ,i,fire,_,eq⟩ := Execution.fired_of_action valid seen
  have present {p : Fact TheoryTerm} (mem : p ∈ ep.1.premises) (name : p.name = "K") (args : (p.inst m.equations σ).args = [m.cls x]) :
      bit L (m.cls x) = false := by
    have clear := L.protectedPremises fire p mem
    exact congrFun (clear _ (by
      change _ ∈ ((L.columns.lookup p.name).getD []).filterMap (fun n => (p.inst m.equations σ).args[n]?)
      rw [name,publicColumn,args]
      exact List.mem_singleton_self _)) []
  cases m with
  | cp =>
    let r := (allRules .cp)[40]
    change ep ∈ [(r,r.actions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    exact present (p := r.premises[0]) (List.getElem_mem ..) rfl (congrArg Fact.args eq)
  | up =>
    let r := (allRules .up)[34]
    change ep ∈ [(r,r.actions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    exact present (p := r.premises[0]) (List.getElem_mem ..) rfl (congrArg Fact.args eq)

def secretTags (role tag : String) : List Tag := [⟨0,[.left],role⟩,⟨1,[],tag⟩]
def secretSites (m : Variant) (role tag : String) :=
  (m.theory.emitters "Secret").filter fun ep => (secretTags role tag).all fun s => s.fits ep.2

theorem captureSecret (valid : ex.Valid m.theory.sig m.theory.protocolAndDeductionRules) (role tag : String)
    {who x : M} {t} (seen : ex.trace.actionOccursAt (row "Secret" [m.cls (pair (lit role) who),m.cls (lit tag),m.cls x]) t) :
    ∃ ep ∈ secretSites m role tag, ∃ i σ, Execution.Fired m.theory ex i ep.1 σ ∧ t = ((i+1 : Nat) : Rat) ∧
      (ep.2.inst m.equations σ).args[2]? = some (m.cls x) := by
  let sig := AgreementEvents.signature m
  obtain ⟨ep,he,σ,i,fire,time,args⟩ := Execution.firedTagged valid sig seen (secretTags role tag) (by
    intro s mem
    simp only [secretTags,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact congrArg some (left_pair sig.fstEq (lit role) who)
    · rfl)
  exact ⟨ep,he,i,σ,fire,time,col args 2⟩

end CorpusLarge.Prose.Derivation
