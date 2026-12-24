import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.HandoverN2Registration

namespace «5G_n2_handover».Amf
open Tamarin.Semantics GroundExecution Seaf Subscriber Exposure ConstructorOccurrence
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

abbrev cipher : Pattern := { name := "senc", retained := some (.arg 0), views := fun f => if f.text == "sdec" then some (.project true (.arg 0)) else none }
theorem cipherLaws (guard : Guard E) : (model cipher guard).Respects E := by
  intro e he σ
  apply Prod.ext
  · rw [payload,payload]; exact Msg.cls_eq_iff.mpr (.inst he σ)
  · change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5]] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | rfl | funext p; exact (Bool.or_assoc ..).symm | funext p; exact Bool.or_comm ..

def cipherColumns : Columns := [("In",[0]),("Intermediate_key",[3]),("K",[0]),("Out",[0]),
  ("Sec",[3]),("Session_key",[2]),("SndS",[3])]
abbrev cipherSites := obligations cipher cipherColumns rules
theorem pairNotPublic (a b : Seaf.M) (name : String) : cls (.app "pair" [a,b]) ≠ cls (lit name) :=
  Ne.symm (TamarinDyLean.public_ne_free_app signatureOK (by decide) name.toUTF8
    (by decide : TamarinDyLean.freeSym T.sig "pair" = true) [a,b] (by decide : T.sig.hasSym "pair" 2 = true))

/-- The encrypted registration-complete message was emitted by a UE with this
AMF key. Public encryption would require a public copy of the key. -/
theorem registrationAuthenticated {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (finish : Execution.Fired T ex i R[39] σ) (e : Basis ex) (m : Mode)
    (value : cls (amf σ) = cls (m.value e.base)) (safe : Shielded e m) :
    RegistrationRun ex (cls (e.subst supi)) (cls (e.subst cn)) (m.value e.base) := by
  classical
  let want := [cls (lit "registration_complete"),cls (m.value e.base)]
  let input := R[39].premises[3]
  have dirty : ¬ Clear (exactArgs want) (cipherLaws _) cipherColumns (input.inst E σ) := by
    apply dirtyAt (symbol := cipher) (t := input.args[0]) (args := [.pub "registration_complete",.var ⟨"K_AMF",.msg⟩])
      (cipherLaws _) cipherColumns (List.mem_singleton_self _) (by decide +kernel)
    change decide ([cls (lit "registration_complete"),cls (amf σ)] = want) = true
    exact decide_eq_true (congrArg (fun x => [cls (lit "registration_complete"),x]) value)
  obtain ⟨ep,found,τ,u,_,made,hit⟩ := earlier cipher (exactArgs want) (cipherLaws _) cipherColumns valid finish input
    (List.getElem_mem ..) dirty
  change ep ∈ [cipherSites[0],cipherSites[1],cipherSites[2],cipherSites[3],cipherSites[4],cipherSites[5],
    cipherSites[6],cipherSites[7],cipherSites[8],cipherSites[9],cipherSites[10],cipherSites[11]] at found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    have args := arguments_of_hit (symbol := cipher) hit
    have txt := Option.some.inj (congrArg (fun xs : List Seaf.Q => xs[0]?) args)
    have key := Option.some.inj (congrArg (fun xs : List Seaf.Q => xs[1]?) args)
    first
      | exact (pairNotPublic _ _ _ txt).elim
      | exact (distinctTags (s := "handover_confirm") (t := "registration_complete") (by decide) txt).elim
      | exact (distinctTags (s := "registration_accept") (t := "registration_complete") (by decide) txt).elim
      | exact registrationRun valid made (.inl rfl) e m key
      | exact registrationRun valid made (.inr rfl) e m key
      | skip
  apply False.elim
  apply kdfInputExcluded safe made T.protocolAndDeductionRules[55].premises[1] (List.getElem_mem ..)
  change (⟨"K",true,[cls (msg τ "x2")]⟩ : GFact FV PV E) = _
  rw [show cls (msg τ "x2") = cls (m.value e.base) from key,m.shape e]

end «5G_n2_handover».Amf
