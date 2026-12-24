import External.Shared.ProSeAKA.AuthenticatorFields
import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.AuthenticationResponse

namespace CP_5G_Prose_authentication_protocol.EapAuthenticators
open Tamarin.Semantics CorpusLarge.Prose CorpusLarge.Prose.Derivation ConstructorOccurrence Exposure
abbrev m := Variant.cp
abbrev T := m.theory
abbrev R := T.rules
abbrev E := m.equations
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192

abbrev purpose (sub : M) (label : String) := pair (lit "EAPAKA") (pair sub (lit label))
abbrev inner (k n info : M) := deriveKey (cipherPair k n) info
abbrev authKey (k n info sub : M) (label : String) := deriveKey (inner k n info) (purpose sub label)

private theorem separatePurpose {k n info sub k' n' info' sub' : M} (h :
    m.cls (authKey k n info sub "K_ausf") = m.cls (authKey k' n' info' sub' "K_aut")) : False := by
  have payload := (binaryFields m (name := "KDF") (by decide) h).2
  have label := (AgreementEvents.parts m (AgreementEvents.parts m payload).2).2
  exact (by decide : "K_ausf" ≠ "K_aut") ((AgreementEvents.signature m).literals _ _ label)

private theorem responseNotPair (k n x y : M) (eq : m.cls (call "f2" k n) = m.cls (pair x y)) : False := by
  let g : Guard E := fun _ => true
  let law := cryptoLaws m "f2" (by decide) g
  have e := congrFun (congrArg Prod.snd ((ConstructorOccurrence.model (observe "f2") g).sound law (Msg.cls_eq_iff.mp eq))) []
  rw [observedApplication (observe "f2") g _] at e
  exact Bool.noConfusion (show true = false from e)

private def checkAuth := nestedCheck (observe "KDF") (columns m)
  (checkedInputs (nestedCheck (observe "KDF") (seedColumns m) (checkedInputs (fromPremises (observe "f3") (columns m)) 0)) 0)
private abbrev sites := (obligations (observe "KDF") (columns m) (allRules m)).filter fun ep =>
  !(checkedInputs checkAuth 0 ep.1 ep.2)

private theorem keyFields {k n info sub k' n' info' sub' : M} (h :
    m.cls (authKey k n info sub "K_aut") = m.cls (authKey k' n' info' sub' "K_aut")) :
    m.cls k = m.cls k' ∧ m.cls n = m.cls n' ∧ m.cls info = m.cls info' := by
  have seeds := (binaryFields m (name := "KDF") (by decide) h).1
  have base := binaryFields m (name := "KDF") (by decide) seeds
  have ck := (AgreementEvents.parts m base.1).1
  have parts := binaryFields m (name := "f3") (by decide) ck
  exact ⟨parts.1,parts.2,base.2⟩

variable {ex : m.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include valid in
theorem challenge {i σ} (recv : Execution.Fired T ex i R[24] σ) (clean : Uncompromised m ex σ) :
    ∃ j τ, j < i ∧ Execution.Fired T ex j R[21] τ ∧ Identity m τ σ ∧ m.cls (fr τ "RAND") = m.cls (v σ "RAND") ∧
      m.cls (v τ "idSN") = m.cls (v σ "idSN") ∧ m.cls (v τ "Nonce1") = m.cls (fr σ "Nonce1") := by
  classical
  have record := clientRecord (m := m) valid recv
  let C : Context m ex := ⟨valid,σ,record,clean⟩
  let input := R[24].premises[2].args[0]
  let xs := argumentList "KDF" input
  let want := xs.map fun t => m.cls (t.inst σ)
  let law := cryptoLaws m "KDF" (by decide) (exactArgs want)
  have dirty := dirtyAt law (columns m) (σ := σ) (p := R[24].premises[2]) (t := input)
    (by decide +kernel) (args := xs) (by decide +kernel) (decide_eq_true rfl)
  let info := pair (pair (lit "5G") (v σ "idSN")) (call "xor" (.app "union" [v σ "SqnUE",v σ "dif"]) (call "f5" (fr σ "k") (v σ "RAND")))
  have marked := C.cpMarked (v σ "RAND") info (purpose (fr σ "supi") "K_aut")
  obtain ⟨ep,he,τ,j,lt,made,hit⟩ := C.cpKeys.origin valid (observe "KDF") (columns m) want law 0 [] marked recv R[24].premises[2] (List.getElem_mem ..) dirty
  change ep ∈ [sites[0],sites[1],sites[2],sites[3],sites[4],sites[5],sites[6]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have args := arguments_of_hit hit
    obtain ⟨key,rand,context⟩ := keyFields (Option.some.inj (col args 0))
    have network := (AgreementEvents.parts m (AgreementEvents.parts m context).1).2
    have id := matchingRecords valid (homeRecord (m := m) valid made) record key
    exact ⟨j,τ,lt,made,id,rand,network,(AgreementEvents.parts m (AgreementEvents.parts m (AgreementEvents.parts m (Option.some.inj (col args 1))).2).2).2⟩
  · exact (separatePurpose (Option.some.inj (col (arguments_of_hit hit) 0))).elim
  · exact (separatePurpose (Option.some.inj (col (arguments_of_hit hit) 0))).elim
  · exact (responseNotPair _ _ _ _ (Option.some.inj (col (arguments_of_hit hit) 1))).elim
  · exact (separatePurpose (Option.some.inj (col (arguments_of_hit hit) 0))).elim
  · exact (separatePurpose (Option.some.inj (col (arguments_of_hit hit) 0))).elim
  · exact (separatePurpose (Option.some.inj (col (arguments_of_hit hit) 0))).elim

include valid in
theorem response {i σ} (recv : Execution.Fired T ex i R[30] σ) (clean : Uncompromised m ex σ) :
    ∃ j τ, j < i ∧ Execution.Fired T ex j R[24] τ ∧ Identity m τ σ ∧ m.cls (v τ "RAND") = m.cls (fr σ "RAND") ∧
      m.cls (v τ "idSN") = m.cls (v σ "idSN") := by
  classical
  obtain ⟨_,ρ,_,sent,home,nonce,expected⟩ := AuthenticationResponse.challenge valid recv
  obtain ⟨j0,π,reg,link⟩ := homeRecord (m := m) valid sent
  have record : Record m ex σ := ⟨j0,π,reg,link.trans home⟩
  let C : Context m ex := ⟨valid,σ,record,clean⟩
  let input := R[30].premises[1].args[3]
  let xs := argumentList "KDF" input
  let want := xs.map fun t => m.cls (t.inst σ)
  let law := cryptoLaws m "KDF" (by decide) (exactArgs want)
  have dirty := dirtyAt law (columns m) (σ := σ) (p := R[30].premises[1]) (t := input)
    (by decide +kernel) (args := xs) (by decide +kernel) (decide_eq_true rfl)
  let info := pair (pair (lit "5G") (v σ "idSN")) (call "xor" (v σ "SqnNext") (call "f5" (fr σ "k") (fr σ "RAND")))
  have marked := C.cpMarked (fr σ "RAND") info (purpose (fr σ "supi") "K_aut")
  obtain ⟨ep,he,τ,j,lt,made,hit⟩ := C.cpKeys.origin valid (observe "KDF") (columns m) want law 0 [] marked recv R[30].premises[1] (List.getElem_mem ..) dirty
  change ep ∈ [sites[0],sites[1],sites[2],sites[3],sites[4],sites[5],sites[6]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (responseNotPair _ _ _ _ (expected.trans (Option.some.inj (col (arguments_of_hit hit) 1)).symm)).elim
  · exact (separatePurpose (Option.some.inj (col (arguments_of_hit hit) 0))).elim
  · exact (separatePurpose (Option.some.inj (col (arguments_of_hit hit) 0))).elim
  · have args := arguments_of_hit hit
    obtain ⟨key,rand,context⟩ := keyFields (Option.some.inj (col args 0))
    have network := (AgreementEvents.parts m (AgreementEvents.parts m context).1).2
    have id := matchingRecords valid (clientRecord (m := m) valid made) record key
    exact ⟨j,τ,lt,made,id,rand,network⟩
  · exact (separatePurpose (Option.some.inj (col (arguments_of_hit hit) 0))).elim
  · exact (separatePurpose (Option.some.inj (col (arguments_of_hit hit) 0))).elim
  · exact (separatePurpose (Option.some.inj (col (arguments_of_hit hit) 0))).elim

end CP_5G_Prose_authentication_protocol.EapAuthenticators
