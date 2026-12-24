import External.Shared.ProSeAKA.Registration

namespace CorpusLarge.Prose.AgreementEvents
open Tamarin.Semantics TupleTags
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev message (a b : String) (x : M) := pair (lit a) (pair (lit b) x)
abbrev data (a b k : String) (x : M) := message a b (pair (lit k) x)
def tags (a b : String) : List Tag := [⟨2,[.left],a⟩,⟨2,[.right,.left],b⟩]
def dataTags (a b k : String) : List Tag := tags a b ++ [⟨2,[.right,.right,.left],k⟩]

theorem signature (m : Variant) : TagSignature FV PV m.equations := by
  cases m
  · exact CP_5G_Prose_authentication_protocol.Path.signature
  · exact UP_5G_Prose_authentication_protocol.Path.signature

theorem dataCong (m : Variant) (a b k : String) {x y : M} (h : m.cls x = m.cls y) :
    m.cls (data a b k x) = m.cls (data a b k y) := pairClassCong rfl (pairClassCong rfl (pairClassCong rfl h))

theorem parts (m : Variant) {a b c d : M} (h : m.cls (pair a b) = m.cls (pair c d)) :
    m.cls a = m.cls c ∧ m.cls b = m.cls d := pairClassParts (signature m).fstEq (signature m).sndEq h

abbrev Compromised (m : Variant) (ex : m.Exe) (t : Rat) := ∃ x : M, x.Built m.theory.sig ∧ ∃ k : M, k.Built m.theory.sig ∧ ∃ u,
  ex.trace.actionOccursAt (row "Rev" [m.cls x,m.cls (pair (lit "k") k)]) u ∧ ex.trace.actionOccursAt (row "Honest" [m.cls x]) t

theorem quiet {m : Variant} {ex : m.Exe} {t i r σ} (fire : Execution.Fired m.theory ex i r σ)
    (honest : ex.trace.actionOccursAt (row "Honest" [m.cls (fr σ "supi")]) t) (clean : ¬ Compromised m ex t) :
    Uncompromised m ex σ := by
  rintro ⟨u,seen⟩
  have built (x : String) : (fr σ x).Built m.theory.sig := m.theory.built_term (by cases m <;> intro h <;> contradiction)
    fire.sorted (.var ⟨x,.fresh⟩) (by cases m <;> rfl)
  exact clean ⟨_,built "supi",_,built "k",u,seen,honest⟩

private theorem leftPair (m : Variant) (a b : M) : MsgE.applySym "fst" [m.cls (pair a b)] = m.cls a :=
  left_pair (signature m).fstEq _ _
private theorem rightPair (m : Variant) (a b : M) : MsgE.applySym "snd" [m.cls (pair a b)] = m.cls b :=
  right_pair (signature m).sndEq _ _

def Candidate (m : Variant) (a b : String) (k : Option String) :=
  (m.theory.emitters "Commit").filter fun ep => (match k with | none => tags a b | some s => dataTags a b s).all (fun t => t.fits ep.2)

variable {m : Variant} {ex : m.Exe} (valid : ex.Valid m.theory.sig m.theory.protocolAndDeductionRules)

include valid in
theorem capture (a b : String) {x y z : M} {t}
    (seen : ex.trace.actionOccursAt (row "Commit" [m.cls x,m.cls y,m.cls (message a b z)]) t) :
    ∃ ep ∈ Candidate m a b none, ∃ i σ, Execution.Fired m.theory ex i ep.1 σ ∧ t = ((i+1 : Nat) : Rat) ∧
      (ep.2.inst m.equations σ).args = [m.cls x,m.cls y,m.cls (message a b z)] := by
  obtain ⟨ep,he,σ,i,fire,time,args⟩ := Execution.firedTagged valid (signature m) seen (tags a b) (by
    intro tag mem
    simp only [tags,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl <;> simp [Tag.holds,message,field,leftPair,rightPair,lit,PubConst.const])
  exact ⟨ep,he,i,σ,fire,time,args⟩

include valid in
theorem captureData (a b k : String) {x y z : M} {t}
    (seen : ex.trace.actionOccursAt (row "Commit" [m.cls x,m.cls y,m.cls (data a b k z)]) t) :
    ∃ ep ∈ Candidate m a b (some k), ∃ i σ, Execution.Fired m.theory ex i ep.1 σ ∧ t = ((i+1 : Nat) : Rat) ∧
      (ep.2.inst m.equations σ).args = [m.cls x,m.cls y,m.cls (data a b k z)] := by
  obtain ⟨ep,he,σ,i,fire,time,args⟩ := Execution.firedTagged valid (signature m) seen (dataTags a b k) (by
    intro tag mem
    simp only [dataTags,tags,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> simp [Tag.holds,data,message,field,leftPair,rightPair,lit,PubConst.const])
  exact ⟨ep,he,i,σ,fire,time,args⟩

end CorpusLarge.Prose.AgreementEvents
