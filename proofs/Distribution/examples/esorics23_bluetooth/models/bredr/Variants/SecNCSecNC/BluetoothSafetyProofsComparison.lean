import Distribution.examples.esorics23_bluetooth.models.bredr.Shared.BluetoothSafetyProofsPrivacy
import Distribution.examples.esorics23_bluetooth.models.bredr.Shared.BluetoothSafetyProofsEvidence

namespace Bluetooth.Contents.NC
open Tamarin.Semantics Bluetooth.DH.Numeric
noncomputable section

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {ex : Ex} {i j : Nat} {σ τ : GS}

abbrev codeI (σ : GS) := cls (.app "g" [msg σ "pkI",msg σ "pkR",fr σ "ni",msg σ "nr"])
abbrev codeR (σ : GS) := cls (.app "g" [msg σ "pkI",msg σ "pkR",msg σ "ni",fr σ "nr"])

def Confirmed (ex : Ex) := ∃ i σ j τ, Fire .nc ex i ncRules[16] σ ∧ Fire .nc ex j ncRules[13] τ ∧
  codeI σ = codeR τ

theorem confirmed (valid : Valid .nc ex) (step : Fire .nc ex i ncRules[23] σ) : Confirmed ex := by
  obtain ⟨j,ρ,a,h⟩ := source valid step ncRules[23].premises[1] (.tail _ (.head _))
    ncRules[16] ncRules[16].conclusions[1] rfl
  obtain ⟨k,υ,b,g⟩ := source valid step ncRules[23].premises[3] (.tail _ (.tail _ (.tail _ (.head _))))
    ncRules[13] ncRules[13].conclusions[1] rfl
  exact ⟨j,ρ,k,υ,a,b,(List.cons.inj (h.trans g.symm)).1⟩

theorem sameCodes (valid : Valid .nc ex) (one : Stages .nc ex) (ok : Confirmed ex)
    (a : Fire .nc ex i ncRules[16] σ) (b : Fire .nc ex j ncRules[13] τ) : codeI σ = codeR τ := by
  obtain ⟨u,η,v,ρ,c,d,eq⟩ := ok
  have init := singleRoute valid "InitDoECDH" "InitSecNCSendRandom"
    ["InitBeginECDH","InitComputeECDH","InitEndECDH","InitSecNCSendRandom"] one.init (by decide +kernel)
  have resp := singleRoute valid "RespDoECDH" "RespSecNCSendConfirm"
    ["RespComputeECDH","RespEndECDH","RespSecNCSendConfirm"] one.resp (by decide +kernel)
  have h : codeI σ = codeI η := displayUnique init (r := ncRules[16]) (p := ncRules[16].premises[0])
    (.head _) rfl rfl ⟨i,σ,a,rfl⟩ ⟨u,η,c,rfl⟩
  have k : codeR ρ = codeR τ := displayUnique resp (r := ncRules[13]) (p := ncRules[13].premises[0])
    (.head _) rfl rfl ⟨v,ρ,d,rfl⟩ ⟨j,τ,b,rfl⟩
  exact h.trans (eq.trans k)

theorem nonces (valid : Valid .nc ex) (a : Fire .nc ex i ncRules[16] σ)
    (b : Fire .nc ex j ncRules[13] τ) : nonce σ "ni" ≠ nonce τ "nr" := by
  obtain ⟨_,ρ,c,h⟩ := source valid a ncRules[16].premises[0] (.head _)
    ncRules[15] ncRules[15].conclusions[0] rfl
  obtain ⟨_,υ,d,g⟩ := source valid b ncRules[13].premises[0] (.head _)
    ncRules[12] ncRules[12].conclusions[0] rfl
  have h1 : nonce ρ "ni" = nonce σ "ni" := Option.some.inj (congrArg (·[7]?) h)
  have h2 : nonce υ "nr" = nonce τ "nr" := Option.some.inj (congrArg (·[7]?) g)
  rw [← h1,← h2]
  exact separate valid c d (.tail _ (.head _)) (.tail _ (.head _)) (by decide +kernel)

theorem init (valid : Valid .nc ex) (step : Fire .nc ex i (rf 27) σ) :
    ∃ j τ, Fire .nc ex j ncRules[16] τ ∧ Confirmed ex ∧
      sub σ "pkI" = sub τ "pkI" ∧ sub σ "pkR" = sub τ "pkR" ∧
      nonce σ "ni" = nonce τ "ni" ∧ sub σ "nr" = sub τ "nr" := by
  obtain ⟨_,ρ,done,h⟩ := source valid step (rf 27).premises[0] (.head _) ncRules[17] ncRules[17].conclusions[0] rfl
  obtain ⟨_,_,user,_⟩ := source valid done ncRules[17].premises[1] (.tail _ (.head _))
    ncRules[23] ncRules[23].conclusions[0] rfl
  obtain ⟨j,τ,showed,g⟩ := source valid done ncRules[17].premises[0] (.head _)
    ncRules[16] ncRules[16].conclusions[0] rfl
  have eq := (congrArg (List.take 9) h.symm).trans g.symm
  exact ⟨j,τ,showed,confirmed valid user,Option.some.inj (congrArg (·[4]?) eq),
    Option.some.inj (congrArg (·[5]?) eq),Option.some.inj (congrArg (·[7]?) eq),
    Option.some.inj (congrArg (·[8]?) eq)⟩

theorem resp (valid : Valid .nc ex) (step : Fire .nc ex i (rf 29) σ) :
    ∃ j τ, Fire .nc ex j ncRules[13] τ ∧ Confirmed ex ∧
      sub σ "pkI" = sub τ "pkI" ∧ sub σ "pkR" = sub τ "pkR" ∧
      nonce σ "nr" = nonce τ "nr" ∧ sub σ "ni" = sub τ "ni" := by
  obtain ⟨_,ρ,done,h⟩ := source valid step (rf 29).premises[0] (.head _) ncRules[14] ncRules[14].conclusions[0] rfl
  obtain ⟨_,_,user,_⟩ := source valid done ncRules[14].premises[1] (.tail _ (.head _))
    ncRules[23] ncRules[23].conclusions[1] rfl
  obtain ⟨j,τ,showed,g⟩ := source valid done ncRules[14].premises[0] (.head _)
    ncRules[13] ncRules[13].conclusions[0] rfl
  have eq := (congrArg (List.take 9) h.symm).trans g.symm
  exact ⟨j,τ,showed,confirmed valid user,Option.some.inj (congrArg (·[5]?) eq),
    Option.some.inj (congrArg (·[4]?) eq),Option.some.inj (congrArg (·[7]?) eq),
    Option.some.inj (congrArg (·[8]?) eq)⟩

theorem agreement (θ : Valuation FV PV) (sorts : θ.RespectsSorts reference.sig)
    (valid : Valid .nc ex) (admitted : Reading.nc.theory.Admits ex.trace) : Agreement .nc ex := by
  have privacy := privateComparison θ sorts valid admitted
  have one := stages θ sorts valid admitted
  refine ⟨privacy.safe,privacy.secretI,privacy.secretR,onceI one,onceR one,?_,?_,?_⟩
  · intro i σ step
    obtain ⟨j,τ,a,ok,_,_,ni,nr⟩ := init valid step
    obtain ⟨_,_,_,_,_,b,_⟩ := id ok
    have same := Contents.comparison (sameCodes valid one ok a b)
    left
    rw [ni,nr,sub,same.2.2.2]
    exact nonces valid a b
  · intro i σ step
    obtain ⟨j,τ,b,ok,_,_,nr,ni⟩ := resp valid step
    obtain ⟨_,_,_,_,a,_,_⟩ := id ok
    have same := Contents.comparison (sameCodes valid one ok a b)
    left
    rw [nr,ni,sub,← same.2.2.1]
    exact Ne.symm (nonces valid a b)
  · intro i j σ τ a b _
    obtain ⟨_,_,c,ok,pi,pr,_,_⟩ := init valid a
    obtain ⟨_,_,d,_,qi,qr,_,_⟩ := resp valid b
    have same := Contents.comparison (sameCodes valid one ok c d)
    exact ⟨pi.trans (same.1.trans qi.symm),pr.trans (same.2.1.trans qr.symm)⟩

end
end Bluetooth.Contents.NC
