import Distribution.examples.esorics23_bluetooth.models.bredr.Shared.BluetoothSafetyProofsCoordinates

namespace Bluetooth.Contents.OOB
open Tamarin.Semantics
noncomputable section

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {s : Reading} {ex : Ex} {i j : Nat} {σ τ : GS}

def Own (s : Reading) (ex : Ex) (r : Rule) (pk : Q) :=
  ∃ i σ, Fire s ex i r σ ∧ ((r.inst E σ).conclusions[0]?.bind (fun f => f.args[4]?)) = some pk

def Evidence (s : Reading) (ex : Ex) (r : Rule) (pk other key : Q) :=
  Own s ex r pk ∧ Computed pk other key

theorem ownEqual {r : Rule} {a b : Q} {name : String}
    (prior : Bluetooth.DH.Numeric.Single s.theory ex name)
    (p : Fact TheoryTerm) (mem : p ∈ r.premises) (linear : p.persistent = false)
    (tag : p.name = name) (left : Own s ex r a) (right : Own s ex r b) : a = b := by
  obtain ⟨i,σ,f,hx⟩ := left
  obtain ⟨j,τ,g,hy⟩ := right
  obtain rfl := LinearStages.unique prior f g mem mem linear linear tag tag trivial trivial
  rw [f.same.symm.trans g.same] at hx
  exact Option.some.inj (hx.symm.trans hy)

theorem ownI (valid : Valid s ex) (one : Stages s ex) {a b : Q}
    (first : Own s ex (rf 9) a) (second : Own s ex (rf 9) b) : a = b := by
  have prior := singleRoute valid "InitDoECDH" "InitComputeECDH" ["InitBeginECDH","InitComputeECDH"]
    one.init (by cases s <;> decide +kernel)
  exact ownEqual prior (rf 9).premises[0] (.head _) rfl rfl first second

theorem ownR (valid : Valid s ex) (one : Stages s ex) {a b : Q}
    (first : Own s ex (rf 11) a) (second : Own s ex (rf 11) b) : a = b := by
  have prior := singleRoute valid "RespDoECDH" "RespComputeECDH" ["RespComputeECDH"]
    one.resp (by cases s <;> decide +kernel)
  exact ownEqual prior (rf 11).premises[0] (.head _) rfl rfl first second

abbrev keyResult (σ : GS) (name : String) := point (msg σ "r") (raise (msg σ "n") (fr σ name))
abbrev takeFields (xs : List Q) := (xs.drop 4).take 3

theorem createdI (valid : Valid s ex) (fire : Fire s ex i (rf 9) σ) :
    Evidence s ex (rf 9) (sub σ "pkIx") (cls (fixed (msg σ "n"))) (cls (keyResult σ "is")) := by
  obtain ⟨_,ρ,a,h⟩ := source valid fire (rf 9).premises[0] (.head _) (rf 8) (rf 8).conclusions[0]
    (by cases s <;> rfl)
  obtain ⟨_,υ,b,g⟩ := source valid a (rf 8).premises[0] (.head _) (rf 7) (rf 7).conclusions[0]
    (by cases s <;> rfl)
  have he : nonce υ "is" = nonce σ "is" := (Option.some.inj (congrArg (·[4]?) g)).trans
    (Option.some.inj (congrArg (·[6]?) h))
  let p := share (fr υ "is")
  have eq : cls (.app "pair" [p,p]) = cls (.app "pair" [msg σ "pkIx",msg σ "pkIy"]) :=
    (Option.some.inj (congrArg (·[5]?) g)).trans (Option.some.inj (congrArg (·[4]?) h))
  have same := pairClassParts (by decide +kernel) (by decide +kernel) eq
  exact ⟨⟨i,σ,fire,rfl⟩,fr σ "is",msg σ "n",msg σ "r",
    same.1.symm.trans (samePoint (sameExponent base he)),rfl,rfl⟩

theorem createdR (valid : Valid s ex) (fire : Fire s ex i (rf 11) σ) :
    Evidence s ex (rf 11) (sub σ "pkRx") (cls (fixed (msg σ "n"))) (cls (keyResult σ "rs")) := by
  obtain ⟨_,ρ,a,h⟩ := source valid fire (rf 11).premises[0] (.head _) (rf 10) (rf 10).conclusions[0]
    (by cases s <;> rfl)
  have he : nonce ρ "rs" = nonce σ "rs" := Option.some.inj (congrArg (·[6]?) h)
  let p := share (fr ρ "rs")
  have eq : cls (.app "pair" [p,p]) = cls (.app "pair" [msg σ "pkRx",msg σ "pkRy"]) :=
    Option.some.inj (congrArg (·[4]?) h)
  have same := pairClassParts (by decide +kernel) (by decide +kernel) eq
  exact ⟨⟨i,σ,fire,rfl⟩,fr σ "rs",msg σ "n",msg σ "r",
    same.1.symm.trans (samePoint (sameExponent base he)),rfl,rfl⟩

theorem moveEvidence {r : Rule} {a b k x y z : Q} (h : [a,b,k] = [x,y,z])
    (orig : Evidence s ex r a b k) : Evidence s ex r x y z := by
  simp only [List.cons.injEq] at h
  rw [← h.1,← h.2.1,← h.2.2.1]
  exact orig

abbrev actI (s : Reading) := s.theory.rules[14]'(by cases s <;> decide)
abbrev actR (s : Reading) := s.theory.rules[15]'(by cases s <;> decide)

theorem readyI (mode : s ≠ .nc) (valid : Valid s ex) {r : Rule} (fire : Fire s ex i r σ)
    (p : Fact TheoryTerm) (mem : p ∈ r.premises) (tag : p.name = "InitReadySecOOB")
    (args : (p.inst E σ).args = header σ) :
    Evidence s ex (rf 9) (sub σ "pkI") (sub σ "pkR") (sub σ "dh") := by
  obtain ⟨_,ρ,a,h⟩ := source valid fire p mem (actI s)
    ((actI s).conclusions[1]'(by cases s <;> first | contradiction | decide))
    (by rw [tag]; cases s <;> first | contradiction | rfl)
  obtain ⟨_,τ,b,g⟩ := source valid a ((actI s).premises[0]'(by cases s <;> decide))
    (by cases s <;> exact .head _) (rf 9) (rf 9).conclusions[0]
    (by cases s <;> first | contradiction | rfl)
  cases s <;> first | contradiction | skip
  all_goals exact moveEvidence (congrArg takeFields (g.trans (h.trans args))) (createdI valid b)

theorem readyR (mode : s ≠ .nc) (valid : Valid s ex) {r : Rule} (fire : Fire s ex i r σ)
    (p : Fact TheoryTerm) (mem : p ∈ r.premises) (tag : p.name = "RespReadySecOOB")
    (args : (p.inst E σ).args = reverseHeader σ) :
    Evidence s ex (rf 11) (sub σ "pkR") (sub σ "pkI") (sub σ "dh") := by
  obtain ⟨_,ρ,a,h⟩ := source valid fire p mem (actR s)
    ((actR s).conclusions[1]'(by cases s <;> first | contradiction | decide))
    (by rw [tag]; cases s <;> first | contradiction | rfl)
  obtain ⟨_,τ,b,g⟩ := source valid a ((actR s).premises[0]'(by cases s <;> decide))
    (by cases s <;> exact .head _) (rf 11) (rf 11).conclusions[0]
    (by cases s <;> first | contradiction | rfl)
  cases s <;> first | contradiction | skip
  all_goals exact moveEvidence (congrArg takeFields (g.trans (h.trans args))) (createdR valid b)

end
end Bluetooth.Contents.OOB
