import External.wireguard_autotam.wg_auto_source.StaticDH

namespace Wireguard.StaticDH
open Tamarin.Semantics DHObservation

abbrev Marked (ex : Exe) (m : M) := marked (view ex (cls m)) = true
abbrev mac (a b : M) : M := .app "hmac" [a,b]

theorem macLeft {ex : Exe} {a b : M} (h : Marked ex a) : Marked ex (mac a b) := by
  change marked (view ex (cls a)) || marked (view ex (cls b)) = true
  simp [h]

theorem macRight {ex : Exe} {a b : M} (h : Marked ex b) : Marked ex (mac a b) := by
  change marked (view ex (cls a)) || marked (view ex (cls b)) = true
  simp [h]

theorem shareCongr {x y : M} (eq : cls x = cls y) : cls (dh g x) = cls (dh g y) :=
  Msg.cls_eq_iff.mpr (EqE.cong "exp" [g] [] (Msg.cls_eq_iff.mp eq))

theorem sharedSecret {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ}
    (fire : Execution.Fired T ex i r σ) (s p : Fact TheoryTerm) (hs : s ∈ r.premises) (hp : p ∈ r.premises)
    (sn : s.name = "DHLtk") (pn : p.name = "DHPk") {sk pk : M}
    (sv : (s.inst E σ).args[0]? = some (cls sk)) (pv : (p.inst E σ).args[0]? = some (cls pk))
    (localSafe : ¬ Leaked ex (cls (dh g sk))) (peerSafe : ¬ Leaked ex (cls pk)) :
    Marked ex (dh pk sk) := by
  obtain ⟨ep,he,τ,j,_,localReg,eq⟩ := fire.origin valid s hs
  rw [sn] at he
  change ep ∈ [(R[0],R[0].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨n,value⟩ := localReg.sorted ⟨"dh_ltk",.fresh⟩
  change fvar τ "dh_ltk" = .fresh n at value
  have skEq : cls (fvar τ "dh_ltk") = cls sk := Option.some.inj ((col eq 0).trans sv)
  rw [value] at skEq
  have localMark := registered valid localReg value (fun h => localSafe (shareCongr skEq ▸ h))
  obtain ⟨ep,he,κ,k,_,peerReg,eq'⟩ := fire.origin valid p hp
  rw [pn] at he
  change ep ∈ [(R[0],R[0].conclusions[2])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨m,value'⟩ := peerReg.sorted ⟨"dh_ltk",.fresh⟩
  change fvar κ "dh_ltk" = .fresh m at value'
  have pkEq : cls (dh g (fvar κ "dh_ltk")) = cls pk := Option.some.inj ((col eq' 0).trans pv)
  rw [value'] at pkEq
  have peerMark := registered valid peerReg value' (fun h => peerSafe (pkEq ▸ h))
  change marked (power (view ex (cls pk)) (view ex (cls sk))) = true
  rw [← pkEq,← skEq]
  change marked (power (power publicName (atom (selected ex m))) (atom (selected ex n))) = true
  rw [peerMark,localMark]
  rfl

end Wireguard.StaticDH
