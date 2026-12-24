import External.Shared.ProSeAKA.DerivedSecrecy

namespace UP_5G_Prose_authentication_protocol.SubscriberSecrecy
open Tamarin.Semantics CorpusLarge.Prose CorpusLarge.Prose.Derivation CorpusLarge.Prose.AgreementEvents
abbrev m := Variant.up
abbrev T := m.theory
abbrev R := T.rules
abbrev E := m.equations
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {ex : m.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include valid in
theorem privateKey (home : Bool) {who x : M} {t u}
    (seen : ex.trace.actionOccursAt (row "Secret" [m.cls (pair (lit (if home then "HN" else "remote")) who),m.cls (lit "UPPRUK"),m.cls x]) t)
    (known : ex.trace.actionOccursAt (row "K" [m.cls x]) u) : Compromised m ex t := by
  classical
  apply Classical.byContradiction
  intro leak
  obtain ⟨ep,he,i0,σ0,f0,rfl,args⟩ := captureSecret (m := m) valid _ "UPPRUK" seen
  have contradictionOf (C : Context m ex) (n b : M) (eq : m.cls (deriveKey (cipherPair (fr C.owner "k") n) b) = m.cls x) : False := by
    have marked := C.seedMarked n b
    rw [eq] at marked
    have clear := publicClear valid C.seed (by change (seedColumns .up).lookup "K" = some [0]; decide +kernel) known
    exact Bool.noConfusion (marked.symm.trans clear)
  cases home
  · change ep ∈ [(R[26],R[26].actions[5])] at he
    obtain rfl := List.mem_singleton.mp he
    obtain ⟨ep,he,σ1,i1,lt1,f1,eq1⟩ := f0.origin valid R[26].premises[0] (List.getElem_mem ..)
    change ep ∈ [(R[24],R[24].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    have a1 := congrArg (fun f : GFact FV PV E => f.args) eq1
    have id : Identity m σ1 σ0 := ⟨Option.some.inj (col a1 5),Option.some.inj (col a1 1),Option.some.inj (col a1 4)⟩
    let C : Context m ex := ⟨valid,σ1,clientRecord (m := m) valid f1,
      id.transport (quiet f0 ((f0.firingAt valid).action R[26].actions[24] (List.getElem_mem ..)) leak)⟩
    exact contradictionOf C (v σ1 "RAND") (pair (v σ1 "RAND") (pair (fr σ1 "supi") (fr σ1 "idHN")))
      ((Option.some.inj (col a1 16)).trans (Option.some.inj args))
  · change ep ∈ [(R[21],R[21].actions[3])] at he
    obtain rfl := List.mem_singleton.mp he
    let C : Context m ex := ⟨valid,σ0,homeRecord (m := m) valid f0,
      quiet f0 ((f0.firingAt valid).action R[21].actions[17] (List.getElem_mem ..)) leak⟩
    exact contradictionOf C (fr σ0 "RAND") (pair (fr σ0 "RAND") (pair (fr σ0 "supi") (fr σ0 "idHN"))) (Option.some.inj args)

end UP_5G_Prose_authentication_protocol.SubscriberSecrecy
