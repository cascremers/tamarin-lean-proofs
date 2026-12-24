import External.ssi_reference.ss_theory.Trace
import External.ssi_reference.ss_theory.CS39_3_valid_status_check_precedes_revocation
import TamarinDyLean.ProtocolProofs.PremiseArguments

namespace Reference_SSI
open Tamarin.Semantics CausalPredecessor

theorem CS39_3_revoked_status_check_is_not_followed_by_valid_status_check.proof :
    CS39_3_revoked_status_check_is_not_followed_by_valid_status_check := by
  intro tr adm θ hθ v hv pid hp scred hs status checked
  rintro ⟨valid, validCheck, later⟩
  let cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) Reference_SSI.deep.sig.equations
  obtain ⟨entry, emitter, σ, firing, eqn⟩ := Theory.emitter_of_occurs adm.1 checked
  change entry ∈ [(Reference_SSI.deep.rules[35], Reference_SSI.deep.rules[35].actions[0]), (Reference_SSI.deep.rules[36], Reference_SSI.deep.rules[36].actions[0])] at emitter
  simp only [List.mem_cons, List.not_mem_nil, or_false] at emitter
  rcases emitter with rfl | rfl
  · have key := congrArg Fact.args eqn
    change [_, _, _, cls (.pub "valid".toUTF8)] = [_, _, _, cls (.pub "revoked".toUTF8)] at key
    simp only [List.cons.injEq, and_true] at key
    have impossible := congrArg messageValue key.2.2.2
    exact (by decide : messageValue (cls (.pub "valid".toUTF8)) ≠ messageValue (cls (.pub "revoked".toUTF8))) impossible
  · have key := congrArg Fact.args eqn
    change [_, _, cls (σ ⟨"scred", .msg⟩), _] = [_, _, cls scred, _] at key
    simp only [List.cons.injEq, and_true] at key
    obtain ⟨revoked, xs, _, ⟨updated, same⟩, before⟩ :=
      premiseArguments Reference_SSI.deep ⟨"CredentialStatusUpdated", false, [.arg 0, .arg 1, .arg 2]⟩
        ⟨"RevokedCredential", true, [.arg 0, .pub "valid", .pub "revoked"]⟩
        [⟨"RevokedCredential", true, [.arg 0, .pub "valid", .pub "revoked"]⟩] 3
        (by decide +kernel) (by decide +kernel) (by intro h; contradiction)
        adm.1 firing Reference_SSI.deep.rules[36].premises[1] (List.getElem_mem (l := Reference_SSI.deep.rules[36].premises) (n := 1) (by decide))
        (.head _) (k := [cls (σ ⟨"scred", .msg⟩), cls (.pub "valid".toUTF8), cls (.pub "revoked".toUTF8)]) rfl
    change some [cls (xs 0), cls (xs 1), cls (xs 2)] =
      some [cls (σ ⟨"scred", .msg⟩), cls (.pub "valid".toUTF8), cls (.pub "revoked".toUTF8)] at same
    simp only [Option.some.injEq, List.cons.injEq, and_true] at same
    change tr.actionOccursAt ⟨"CredentialStatusUpdated", false, [cls (xs 0), cls (xs 1), cls (xs 2)]⟩ revoked at updated
    have backwards := CS39_3_valid_status_check_precedes_revocation.proof tr adm θ hθ
      v hv pid hp scred hs valid revoked ⟨validCheck, by
        change tr.actionOccursAt ⟨"CredentialStatusUpdated", false, [cls scred, cls (.pub "valid".toUTF8), cls (.pub "revoked".toUTF8)]⟩ revoked
        grind⟩
    change status < valid at later
    change valid < revoked at backwards
    exact Rat.lt_irrefl (Std.lt_trans backwards (Std.lt_trans before later))

#tamarin_check_axioms CS39_3_revoked_status_check_is_not_followed_by_valid_status_check.proof
end Reference_SSI
