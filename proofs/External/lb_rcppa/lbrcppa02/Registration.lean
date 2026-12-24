import TamarinDyLean.ProtocolProofs.Coaction
import External.lb_rcppa.lbrcppa02.Reachability
import External.lb_rcppa.lbrcppa02.Flow
import TamarinDyLean.ProtocolProofs.ActionArguments
import TamarinDyLean.ProtocolProofs.FiringInduction
import TamarinDyLean.ProtocolProofs.PrefixBudget
import TamarinDyLean.ProtocolProofs.TaggedMessage

namespace LB_RCPPA.Registration
open Tamarin.Semantics GroundExecution Flow
abbrev V := Value T.sig
private abbrev pair (x y : Message) : Message := .app "pair" [x,y]
abbrev identifier (k vid vp : Message) : Message := .app "h" [pair k (pair vid vp)]
variable {tr : Trace FV PV E}

/-- The credential envelope carries the identifier computed by the authority
and the same vehicle identifier appears in its secure-channel address. -/
theorem initialCredential {t σ} (σfire : FiringAt T tr t R[4] σ) :
    ∃ (authority vehicle period key req : V) (u : Rat), u < t ∧
      cls vehicle.term = cls (σ ⟨"vid",.msg⟩) ∧
      cls (identifier key.term vehicle.term period.term) = cls (σ ⟨"ppid",.msg⟩) ∧
      tr.actionOccursAt (row "RegisterVehicle" [cls authority.term,cls vehicle.term,
        cls (identifier key.term vehicle.term period.term),cls period.term,cls key.term,cls req.term]) u := by
  obtain ⟨ep,he,w,wTime,wLt,wfire,wEq⟩ := σfire.taggedOrigin R[4].premises[1] (List.getElem_mem ..) tags [⟨2,[],"credentials"⟩] (by intro tag h; obtain rfl := List.mem_singleton.mp h; rfl)
  change ep ∈ [(R[3],R[3].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  change [cls (w ⟨"RTA",.pub⟩),cls (w ⟨"vid",.msg⟩),cls (.pub "credentials".toUTF8),cls (.app "pair" [.app "h" [.app "pair" [w ⟨"kk",.fresh⟩, .app "pair" [w ⟨"vid",.msg⟩, w ⟨"vp",.fresh⟩]]], .app "pair" [w ⟨"kk",.fresh⟩, .app "pair" [w ⟨"mpk_sig",.msg⟩, w ⟨"mpk_ke",.msg⟩]]])] = [cls (σ ⟨"RTA",.pub⟩),cls (σ ⟨"vid",.msg⟩),cls (.pub "credentials".toUTF8),cls (.app "pair" [σ ⟨"ppid",.msg⟩, .app "pair" [σ ⟨"kk",.msg⟩, .app "pair" [σ ⟨"mpk_sig",.msg⟩, σ ⟨"mpk_ke",.msg⟩]]])] at wEq
  simp only [List.cons.injEq,and_true] at wEq
  have registered := wfire.action R[3].actions[0] (List.getElem_mem ..)
  change tr.actionOccursAt (row "RegisterVehicle" [cls (w ⟨"RTA",.pub⟩),cls (w ⟨"vid",.msg⟩),cls (.app "h" [.app "pair" [w ⟨"kk",.fresh⟩, .app "pair" [w ⟨"vid",.msg⟩, w ⟨"vp",.fresh⟩]]]),cls (w ⟨"vp",.fresh⟩),cls (w ⟨"kk",.fresh⟩),cls (w ⟨"req_id",.msg⟩)]) _ at registered
  have payload := (pairClassParts tags.fstEq tags.sndEq wEq.2.2.2).1
  exact ⟨(⟨w ⟨"RTA",.pub⟩,T.built_term (by intro h; contradiction) wfire.sorted (.var ⟨"RTA",.pub⟩) (by decide +kernel)⟩ : V),
    (⟨w ⟨"vid",.msg⟩,T.built_term (by intro h; contradiction) wfire.sorted (.var ⟨"vid",.msg⟩) (by decide +kernel)⟩ : V),
    (⟨w ⟨"vp",.fresh⟩,T.built_term (by intro h; contradiction) wfire.sorted (.var ⟨"vp",.fresh⟩) (by decide +kernel)⟩ : V),
    (⟨w ⟨"kk",.fresh⟩,T.built_term (by intro h; contradiction) wfire.sorted (.var ⟨"kk",.fresh⟩) (by decide +kernel)⟩ : V),
    (⟨w ⟨"req_id",.msg⟩,T.built_term (by intro h; contradiction) wfire.sorted (.var ⟨"req_id",.msg⟩) (by decide +kernel)⟩ : V),
    wTime,wLt,wEq.2.1,payload,registered⟩

theorem renewalCredential {t σ} (σfire : FiringAt T tr t R[24] σ) :
    ∃ (authority vehicle period key req : V) (u : Rat), u < t ∧
      cls vehicle.term = cls (σ ⟨"vid",.msg⟩) ∧
      cls (identifier key.term vehicle.term period.term) = cls (σ ⟨"ppid",.msg⟩) ∧
      tr.actionOccursAt (row "ReregisterVehicle" [cls authority.term,cls vehicle.term,
        cls (identifier key.term vehicle.term period.term),cls period.term,cls key.term,cls req.term]) u := by
  obtain ⟨ep,he,w,wTime,wLt,wfire,wEq⟩ := σfire.taggedOrigin R[24].premises[1] (List.getElem_mem ..) tags [⟨2,[],"reauth_failure"⟩] (by intro tag h; obtain rfl := List.mem_singleton.mp h; rfl)
  change ep ∈ [(R[23],R[23].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  change [cls (w ⟨"RTA_new",.pub⟩),cls (w ⟨"vid",.msg⟩),cls (.pub "reauth_failure".toUTF8),cls (.app "pair" [.app "h" [.app "pair" [w ⟨"kk",.fresh⟩, .app "pair" [w ⟨"vid",.msg⟩, w ⟨"vp",.fresh⟩]]], .app "pair" [w ⟨"kk",.fresh⟩, .app "pair" [w ⟨"mpk_sig",.msg⟩, w ⟨"mpk_ke",.msg⟩]]])] = [cls (σ ⟨"RTA_new",.pub⟩),cls (σ ⟨"vid",.msg⟩),cls (.pub "reauth_failure".toUTF8),cls (.app "pair" [σ ⟨"ppid",.msg⟩, .app "pair" [σ ⟨"kk",.msg⟩, .app "pair" [σ ⟨"mpk_sig",.msg⟩, σ ⟨"mpk_ke",.msg⟩]]])] at wEq
  simp only [List.cons.injEq,and_true] at wEq
  have registered := wfire.action R[23].actions[0] (List.getElem_mem ..)
  change tr.actionOccursAt (row "ReregisterVehicle" [cls (w ⟨"RTA_new",.pub⟩),cls (w ⟨"vid",.msg⟩),cls (.app "h" [.app "pair" [w ⟨"kk",.fresh⟩, .app "pair" [w ⟨"vid",.msg⟩, w ⟨"vp",.fresh⟩]]]),cls (w ⟨"vp",.fresh⟩),cls (w ⟨"kk",.fresh⟩),cls (w ⟨"req_id",.msg⟩)]) _ at registered
  have payload := (pairClassParts tags.fstEq tags.sndEq wEq.2.2.2).1
  exact ⟨(⟨w ⟨"RTA_new",.pub⟩,T.built_term (by intro h; contradiction) wfire.sorted (.var ⟨"RTA_new",.pub⟩) (by decide +kernel)⟩ : V),
    (⟨w ⟨"vid",.msg⟩,T.built_term (by intro h; contradiction) wfire.sorted (.var ⟨"vid",.msg⟩) (by decide +kernel)⟩ : V),
    (⟨w ⟨"vp",.fresh⟩,T.built_term (by intro h; contradiction) wfire.sorted (.var ⟨"vp",.fresh⟩) (by decide +kernel)⟩ : V),
    (⟨w ⟨"kk",.fresh⟩,T.built_term (by intro h; contradiction) wfire.sorted (.var ⟨"kk",.fresh⟩) (by decide +kernel)⟩ : V),
    (⟨w ⟨"req_id",.msg⟩,T.built_term (by intro h; contradiction) wfire.sorted (.var ⟨"req_id",.msg⟩) (by decide +kernel)⟩ : V),
    wTime,wLt,wEq.2.1,payload,registered⟩

theorem identifierFields {k v p k' v' p' : V}
    (eq : cls (identifier k.term v.term p.term) = cls (identifier k'.term v'.term p'.term)) :
    cls k.term = cls k'.term ∧ cls v.term = cls v'.term := by
  let body (a b c : V) : V := .app "pair" [a,.app "pair" [b,c] (by change T.sig.hasSym "pair" 2 = true; decide)] (by change T.sig.hasSym "pair" 2 = true; decide)
  have built (a b c : V) : ∀ x ∈ [(body a b c).term], x.Built T.sig := by
    intro x h
    obtain rfl := List.mem_singleton.mp h
    exact (body a b c).built
  have one := TamarinDyLean.free_app_arguments signatureOK (f := "h") (by decide +kernel)
    (by change T.sig.hasSym "h" 1 = true; decide) (by change T.sig.hasSym "h" 1 = true; decide) (built k v p) (built k' v' p') eq
  have outer := pairClassParts tags.fstEq tags.sndEq (List.cons.inj one).1
  exact ⟨outer.1,(pairClassParts tags.fstEq tags.sndEq outer.2).1⟩

def Registered (tr : Trace FV PV E) (t : Rat) (args : List Q) : Prop :=
  ∃ (a k v id vehicle : V) (j : Rat), j ≤ t ∧
    args.take 2 = [cls vehicle.term,cls (identifier k.term vehicle.term v.term)] ∧
    tr.actionOccursAt (row "RegisterVehicle" [cls a.term,cls vehicle.term,
      cls (identifier k.term vehicle.term v.term),cls v.term,cls k.term,cls id.term]) j

/-- A renewed signature-key state carries the identifier from the previous
vehicle state. Following it back reaches the initial registration. -/
theorem registeredBefore (adm : T.IsAdmissibleTrace tr) {t r σ} (fire : FiringAt T tr t r σ)
    (p : Fact TheoryTerm) (hp : p ∈ r.premises)
    (name : p.name ∈ ["Vehicle_Sig_Partial","V_Reauth_Wait","V_Auth_Key"]) :
    ∃ u, u < t ∧ Registered tr u (p.inst E σ).args := by
    apply fire.tracked_premise ["Vehicle_Sig_Partial","V_Reauth_Wait","V_Auth_Key"]
      (fun u f => Registered tr u f.args) _ p hp name
    intro label member ep he t τ this ih
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl
    · change ep ∈ [(R[4],R[4].conclusions[0]),(R[24],R[24].conclusions[0])] at he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl
      · obtain ⟨a,vid,v,k,id,j,lt,ve,pe,registered⟩ := initialCredential this
        exact ⟨a,k,v,id,vid,j,Rat.le_of_lt lt,by rw [ve,pe]; rfl,registered⟩
      · obtain ⟨u,lt,a,k,v,id,vid,j,le,key,registered⟩ := ih R[24].premises[0] (List.getElem_mem ..) (by decide +kernel)
        exact ⟨a,k,v,id,vid,j,Rat.le_trans le (Rat.le_of_lt lt),key,registered⟩
    · change ep ∈ [(R[17],R[17].conclusions[1])] at he
      obtain rfl := List.mem_singleton.mp he
      obtain ⟨u,lt,a,k,v,id,vid,j,le,key,registered⟩ := ih R[17].premises[0] (List.getElem_mem ..) (by decide +kernel)
      exact ⟨a,k,v,id,vid,j,Rat.le_trans le (Rat.le_of_lt lt),key,registered⟩
    · change ep ∈ [(R[6],R[6].conclusions[0]),(R[30],R[30].conclusions[0])] at he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl
      · obtain ⟨u,lt,a,k,v,id,vid,j,le,key,registered⟩ := ih R[6].premises[0] (List.getElem_mem ..) (by decide +kernel)
        exact ⟨a,k,v,id,vid,j,Rat.le_trans le (Rat.le_of_lt lt),key,registered⟩
      · exact False.elim (LB_RCPPA.Reachability.noUpdateComplete adm this)

theorem noRenewal (adm : T.IsAdmissibleTrace tr) {t : Rat} {args : List Q}
    (seen : tr.actionOccursAt (row "ReauthSignatureKey" args) t) : False := by
  obtain ⟨ep,he,σ,fire,_⟩ := T.firing_of_action adm.1 seen
  change ep ∈ [(R[24],R[24].actions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨_,_,a,k,v,id,vehicle,j,_,key,registration⟩ :=
    registeredBefore adm fire R[24].premises[0] (List.getElem_mem ..) (by decide +kernel)
  obtain ⟨a',v',p',k',id',l,_,_,freshKey,renewal⟩ := renewalCredential fire
  change [cls (σ ⟨"vid",.msg⟩),cls (σ ⟨"ppid",.msg⟩)] =
    [cls vehicle.term,cls (identifier k.term vehicle.term v.term)] at key
  have original := (List.cons.inj (List.cons.inj key).2).1
  have same := (identifierFields (freshKey.trans original)).1
  rw [same] at renewal
  have time := Theory.fresh_action_time adm.1 (by decide +kernel) 4 4
    (by change (T.protocolAndDeductionRules ++ [freshRule]).all (·.freshArgument "RegisterVehicle" 4) = true; decide +kernel)
    (by change (T.protocolAndDeductionRules ++ [freshRule]).all (·.freshArgument "ReregisterVehicle" 4) = true; decide +kernel)
    rfl rfl registration renewal
  subst l
  exact Theory.exclusive_actions adm.1 "RegisterVehicle" "ReregisterVehicle" rfl rfl (by decide +kernel) registration renewal

theorem initialIdentifier (valid : IsTrace T.sig T.protocolAndDeductionRules tr) {vid ppid : Q} {t : Rat}
    (seen : tr.actionOccursAt (row "SetupSignatureKey" [vid,ppid]) t) :
    ∃ (vehicle k v : V), cls vehicle.term = vid ∧ cls (identifier k.term vehicle.term v.term) = ppid := by
  obtain ⟨ep,he,σ,fire,same⟩ := T.firing_of_action valid seen
  change ep ∈ [(R[4],R[4].actions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨_,vehicle,v,k,_,_,_,vidEq,keyEq,_⟩ := initialCredential fire
  have fields := congrArg (fun f : GFact FV PV E => f.args) same
  change [cls (σ ⟨"vid",.msg⟩),cls (σ ⟨"ppid",.msg⟩)] = [vid,ppid] at fields
  exact ⟨vehicle,k,v,vidEq.trans (List.cons.inj fields).1,keyEq.trans (List.cons.inj (List.cons.inj fields).2).1⟩

end LB_RCPPA.Registration
