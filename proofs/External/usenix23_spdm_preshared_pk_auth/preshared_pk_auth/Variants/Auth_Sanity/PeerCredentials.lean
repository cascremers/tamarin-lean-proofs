import External.usenix23_spdm_preshared_pk_auth.preshared_pk_auth.Variants.Auth_Sanity.Trace
import TamarinDyLean.ProtocolProofs.SignedPayload
import TamarinDyLean.ProtocolProofs.TaggedMessage
import TamarinDyLean.ProtocolProofs.ExposureFlow
import TamarinDyLean.ProtocolProofs.PublicKeyFields

namespace spdm_pk_auth.PeerCredentials
open Tamarin.Semantics GroundExecution
abbrev T := spdm_pk_auth.deep
abbrev E := T.sig.equations
abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
abbrev R := T.rules
abbrev rules := T.protocolAndDeductionRules ++ [freshRule]
abbrev row (s : String) (xs : List (MsgE FV PV E)) : GFact FV PV E := ⟨s,false,xs⟩
variable {tr : Trace FV PV E}

theorem honestKey (valid : IsTrace T.sig T.protocolAndDeductionRules tr) {oid secret pk i}
    (seen : tr.actionOccursAt (row "Honest" [oid,secret,pk]) i) :
    ∃ n, secret = cls (.fresh n) ∧ pk = cls (.app "pk" [.fresh n]) := by
  obtain ⟨ep,hm,σ,fire,eq⟩ := T.firing_of_action valid seen
  change ep ∈ [(R[3],R[3].actions[4]), (R[3],R[3].actions[5]), (R[4],R[4].actions[1])] at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  have data := congrArg (fun f : GFact FV PV E => f.args) eq
  rcases hm with rfl | rfl | rfl
  · obtain ⟨n,value⟩ := fire.sorted ⟨"ltk1",.fresh⟩
    change σ ⟨"ltk1",.fresh⟩ = .fresh n at value
    change [cls (σ ⟨"oid1",.fresh⟩),cls (σ ⟨"ltk1",.fresh⟩),
      cls (.app "pk" [σ ⟨"ltk1",.fresh⟩])] = [oid,secret,pk] at data
    simp only [List.cons.injEq,and_true,value] at data
    exact ⟨n,data.2.1.symm,data.2.2.symm⟩
  · obtain ⟨n,value⟩ := fire.sorted ⟨"ltk2",.fresh⟩
    change σ ⟨"ltk2",.fresh⟩ = .fresh n at value
    change [cls (σ ⟨"oid2",.fresh⟩),cls (σ ⟨"ltk2",.fresh⟩),
      cls (.app "pk" [σ ⟨"ltk2",.fresh⟩])] = [oid,secret,pk] at data
    simp only [List.cons.injEq,and_true,value] at data
    exact ⟨n,data.2.1.symm,data.2.2.symm⟩
  · obtain ⟨n,value⟩ := fire.sorted ⟨"ltk",.fresh⟩
    change σ ⟨"ltk",.fresh⟩ = .fresh n at value
    change [cls (σ ⟨"oid",.fresh⟩),cls (σ ⟨"ltk",.fresh⟩),
      cls (.app "pk" [σ ⟨"ltk",.fresh⟩])] = [oid,secret,pk] at data
    simp only [List.cons.injEq,and_true,value] at data
    exact ⟨n,data.2.1.symm,data.2.2.symm⟩

/-- Each of the two device keys belongs to its own device, even though
the rule allocates and advertises both keys in the same trace step. -/
theorem owner {t σ i oid pk n}
    (honest : tr.actionOccursAt (row "Honest" [oid,cls (.fresh n),pk]) i)
    (fire : FiringAt T tr t R[15] σ)
    (key : cls (σ ⟨"ltkR",.fresh⟩) = cls (.fresh n)) :
    cls (σ ⟨"oidR",.fresh⟩) = oid := by
  obtain ⟨ep,hm,τ,j,_,prior,eq⟩ := fire.origin R[15].premises[1] (List.getElem_mem ..)
  change ep ∈ [(R[3],R[3].conclusions[0])] at hm
  obtain rfl := List.mem_singleton.mp hm
  have device : cls (τ ⟨"oid2",.fresh⟩) = cls (σ ⟨"oidR",.fresh⟩) :=
    Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[1]?) eq)
  have publicEq : cls (.app "pk" [τ ⟨"ltk2",.fresh⟩]) = cls (.app "pk" [σ ⟨"ltkR",.fresh⟩]) :=
    Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[3]?) eq)
  have secret := (SignatureOccurrence.publicKey_injective (E := E) (by decide +kernel) publicEq).trans key
  obtain rfl : i = j := prior.timeOfFreshAction (by decide +kernel)
    (f := row "Honest" [oid,cls (.fresh n),pk]) (x := cls (τ ⟨"ltk2",.fresh⟩)) (.tail _ (.head _)) 1
    (by change rules.all (·.freshArgument "Honest" 1) = true; decide +kernel)
    (congrArg some secret.symm) honest
  have actual := prior.actionsAt honest
  change row "Honest" [oid,cls (.fresh n),pk] ∈ [((R[3].actions[0]).inst E τ),
    (R[3].actions[1]).inst E τ,(R[3].actions[2]).inst E τ,(R[3].actions[3]).inst E τ,
    (R[3].actions[4]).inst E τ,(R[3].actions[5]).inst E τ] at actual
  simp only [List.mem_cons,List.not_mem_nil,or_false] at actual
  rcases actual with h|h|h|h|h|h
  · exact (by decide : "Honest" ≠ "OneSharePK") (congrArg Fact.name h) |>.elim
  · exact (by decide : "Honest" ≠ "OneSharePK") (congrArg Fact.name h) |>.elim
  · exact (by decide : "Honest" ≠ "SecretLtk") (congrArg Fact.name h) |>.elim
  · exact (by decide : "Honest" ≠ "SecretLtk") (congrArg Fact.name h) |>.elim
  · have diff := prior.distinctFreshPremises (by decide +kernel)
      (x := cls (τ ⟨"ltk1",.fresh⟩)) (y := cls (τ ⟨"ltk2",.fresh⟩))
      (.cons_cons _ (.cons_cons _ (List.nil_sublist _)))
    have bad : cls (.fresh n) = cls (τ ⟨"ltk1",.fresh⟩) :=
      Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[1]?) h)
    exact (diff (bad.symm.trans secret.symm)).elim
  · exact device.symm.trans (Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) h.symm))

open Exposure
def columns : Columns := [("AppDataKey",[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
    ("Cert",[0, 1, 2]),
    ("Device",[0, 1, 2, 3]),
    ("In",[0]),
    ("K",[0]),
    ("KeyExchangeInit",[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]),
    ("KeyExchangeResp",[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]),
    ("LTK",[0]),
    ("Measurement",[0, 1]),
    ("Out",[0]),
    ("PK",[0, 1]),
    ("PSK",[0, 1, 2]),
    ("RootCert",[0]),
    ("SharedPK",[0, 1, 2, 3]),
    ("StateInit",[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
    ("StateResp",[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
    ("TrustAnchor",[0])]

theorem excluded {t σ n i oid pk} (honest : tr.actionOccursAt (row "Honest" [oid,cls (.fresh n),pk]) i)
    (fire : FiringAt T tr t rules[39] σ) : cls (σ ⟨"x2",.msg⟩) ≠ cls (.fresh n) := by
  intro eq
  have ok := Exposure.respects (E := E) (by decide +kernel) n
  have safe := safePremiseUsing ok columns (independent "Honest")
    (by change rules.all (checked columns "Honest") = true; decide +kernel)
    (fun fire _ _ h => independent_clear fire (by decide +kernel)
      (by change rules.all (·.freshArgument "Honest" 1) = true; decide +kernel)
      (k := 1) rfl honest h) fire rules[39].premises[1] (List.getElem_mem ..)
  have no := safe (cls (σ ⟨"x2",.msg⟩)) (List.mem_singleton_self _)
  rw [eq] at no
  have bit := congrFun no []
  change decide (n = n) = false at bit
  simp at bit

end spdm_pk_auth.PeerCredentials
