import External.Shared.ProSeAKA.AuthenticatorFields
import TamarinDyLean.ProtocolProofs.PacketLayers
import TamarinDyLean.ProtocolProofs.LabeledDerivation

namespace CorpusLarge.Prose.Derivation
open Tamarin.Semantics ConstructorOccurrence Exposure TupleTags
set_option maxHeartbeats 18000000
set_option maxRecDepth 8192

inductive Stage | master | network | session | traffic deriving DecidableEq, Repr

private def slots (m : Variant) : Stage → List (String × Nat)
  | .master => match m with
    | .up => [("St_1_HN",14),("St_2_UE",16)]
    | .cp => [("St_2_UE",16),("St_2_UE",17),("St_3_UE",16),("St_3_UE",17),
        ("St_2_HN",13),("St_2_HN",14),("St_4_AMF",10),("St_4_relay",14)]
  | .network => match m with
    | .up => [("St_2_relay",14),("St_2_UE",18)]
    | .cp => [("St_2_HN",15),("St_4_AMF",9),("St_4_relay",13),("St_3_UE",18)]
  | .session => match m with
    | .up => [("St_2_relay",17),("St_2_UE",20)]
    | .cp => [("St_4_relay",16),("St_3_UE",19)]
  | .traffic => match m with
    | .up => [("St_2_relay",18),("St_2_relay",19),("St_2_UE",21),("St_2_UE",22)]
    | .cp => [("St_4_relay",17),("St_4_relay",18),("St_3_UE",20),("St_3_UE",21)]

private def channels := ["SndS","Sec","RcvS"]
def policy (m : Variant) (stage : Stage) : PacketPolicy where
  columns := columns m (channels.map (·,3) ++ slots m stage)
  channels := channels
  index := 3
  paths tag :=
    if m == .cp && ["ProseAuthenticateResponse2","relaykeyresponse"].contains tag then
      match stage with
      | .master => [[.right]]
      | .network => [[.left],[.right,.right]]
      | _ => [[]]
    else if m == .up && stage == .network && ["ProseAuthenticateResponse","relay_auth_request"].contains tag then [[.right]]
    else [[]]

abbrev ausfTag : Tag := ⟨1,[.right,.right],"K_ausf"⟩
def ckCheck (m : Variant) := fromPremises (observe "f3") (columns m)
def seedCheck (m : Variant) := nestedCheck (observe "KDF") (seedColumns m) (checkedInputs (ckCheck m) 0)
def ausfCheck := nestedCheck (observe "KDF") (columns .cp) (labeledCheck (checkedInputs (seedCheck .cp) 0) ausfTag)
def masterCheck (m : Variant) := match m with
  | .cp => (policy .cp .master).checkTerm (observe "KDF") (checkedInputs ausfCheck 0)
  | .up => seedCheck .up
def networkCheck (m : Variant) := (policy m .network).checkTerm (observe "KDF") (checkedInputs (masterCheck m) 0)
def sessionCheck (m : Variant) := (policy m .session).checkTerm (observe "KDF") (checkedInputs (networkCheck m) 0)

def skipChannel (r : Rule) := ["secureChannel_compromised_in","secureChannel_compromised_out"].contains r.name
def NoChannelLeak (m : Variant) (ex : m.Exe) := ¬ ∃ x : M, x.Built m.theory.sig ∧ ∃ t,
  ex.trace.actionOccursAt (row "Rev" [m.cls x,m.cls (lit "secureChannel")]) t

theorem packetLaws (m : Variant) : PacketLaws m.equations := by
  refine ⟨AgreementEvents.signature m,?_⟩
  intro s tag x
  cases m with
  | cp =>
    exact TamarinDyLean.public_ne_free_app CP_5G_Prose_authentication_protocol.Path.sessionSig (by decide)
      s.toUTF8 (by decide : TamarinDyLean.freeSym Variant.cp.theory.sig "pair" = true) [lit tag,x] (by decide : Variant.cp.theory.sig.hasSym "pair" 2 = true)
  | up =>
    exact TamarinDyLean.public_ne_free_app UP_5G_Prose_authentication_protocol.Path.sessionSig (by decide)
      s.toUTF8 (by decide : TamarinDyLean.freeSym Variant.up.theory.sig "pair" = true) [lit tag,x] (by decide : Variant.up.theory.sig.hasSym "pair" 2 = true)

theorem noSkip {m : Variant} {ex : m.Exe} (valid : ex.Valid m.theory.sig m.theory.protocolAndDeductionRules)
    (clean : NoChannelLeak m ex) {i r σ} (fire : Execution.Fired m.theory ex i r σ) (mem : r ∈ allRules m) : skipChannel r = false := by
  cases h : skipChannel r with
  | false => rfl
  | true =>
    have bad := List.mem_filter.mpr ⟨mem,h⟩
    cases m <;> change r ∈ [Variant.cp.theory.rules[2],Variant.cp.theory.rules[3]] at bad
    all_goals
      simp only [List.mem_cons,List.not_mem_nil,or_false] at bad
      rcases bad with rfl | rfl
      · exact (clean ⟨v σ "A",fire.sorted ⟨"A",.msg⟩,_,(fire.firingAt valid).action _ (List.getElem_mem (n := 0) (by decide))⟩).elim
      · exact (clean ⟨v σ "B",fire.sorted ⟨"B",.msg⟩,_,(fire.firingAt valid).action _ (List.getElem_mem (n := 0) (by decide))⟩).elim

noncomputable def Context.ausf {ex : Variant.cp.Exe} (C : Context .cp ex) : Layer Variant.cp.theory ex :=
  C.seed.labeled C.valid (observe "KDF") (columns .cp) 0 [] ausfTag (AgreementEvents.signature .cp) (cryptoLaws .cp _ (by decide) _) (by
    change (obligations (observe "KDF") (columns .cp) (allRules .cp)).all (fun ep =>
      labeledCheck (checkedInputs (seedCheck .cp) 0) ausfTag ep.1 ep.2) = true
    decide +kernel)

end CorpusLarge.Prose.Derivation
