import Distribution.examples.esorics23_bluetooth.models.bredr.Shared.BluetoothSafetyProofsPublicKeys

namespace Bluetooth.Contents.OOB
open Tamarin.Semantics
noncomputable section

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {s : Reading} {ex : Ex} {i j : Nat} {σ τ : GS}

abbrev packet (a x p : M) : M :=
  .app "pair" [a,.app "pair" [x,.app "f1" [p,p,x,literal "0"]]]

theorem packetFields {a b x y p q : M} (h : cls (packet a x p) = cls (packet b y q)) :
    cls p = cls q ∧ cls x = cls y := by
  have rest := (pairClassParts (by decide +kernel) (by decide +kernel) h).2
  have data := pairClassParts (by decide +kernel) (by decide +kernel) rest
  exact ⟨(f1 data.2).1,data.1⟩

/-- The receiving rule compares the point in the channel commitment.
The random field was allocated by a sending rule in the opposite role. -/
theorem channelI (mode : s ≠ .nc) (valid : Valid s ex) {r : Rule} (fire : Fire s ex i r σ)
    (p : Fact TheoryTerm) (mem : p ∈ r.premises) (tag : p.name = "InitOOBchannel")
    (args : (p.inst E σ).args = [cls (packet (pub σ "idI") (fr σ "ri") (msg σ "pkI"))]) :
    Own s ex (rf 9) (sub σ "pkI") ∧
      ∀ {j τ}, Fire s ex j (rf 24) τ → nonce τ "rr" ≠ nonce σ "ri" := by
  obtain ⟨ep,found,ρ,k,_,send,same⟩ := fire.origin valid p mem
  have only : s.theory.producers "InitOOBchannel" = [(rf 16,(rf 16).conclusions[1]),
      (rf 18,(rf 18).conclusions[1])] := by cases s <;> first | contradiction | rfl
  rw [tag,only] at found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl | rfl
  · have eq : cls (packet (pub ρ "idI") (fr ρ "ri") (msg ρ "pkI")) =
        cls (packet (pub σ "idI") (fr σ "ri") (msg σ "pkI")) :=
      (List.cons.inj ((congrArg (fun f : Row => f.args) same).trans args)).1
    have parts := packetFields eq
    have made := readyI mode valid send (rf 16).premises[0] (.head _) rfl rfl
    constructor
    · unfold sub
      rw [← parts.1]
      exact made.1
    intro j τ recv
    unfold nonce
    rw [← parts.2]
    exact separate valid recv send (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.head _)))
      (by decide +kernel)
  · have eq : cls (packet (pub ρ "idI") (fr ρ "ri") (msg ρ "pkI")) =
        cls (packet (pub σ "idI") (fr σ "ri") (msg σ "pkI")) :=
      (List.cons.inj ((congrArg (fun f : Row => f.args) same).trans args)).1
    have parts := packetFields eq
    have made := readyI mode valid send (rf 18).premises[0] (.head _) rfl rfl
    constructor
    · unfold sub
      rw [← parts.1]
      exact made.1
    intro j τ recv
    unfold nonce
    rw [← parts.2]
    exact separate valid recv send (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.head _)))
      (by decide +kernel)

/-- The receiving rule compares the point in the channel commitment.
The random field was allocated by a sending rule in the opposite role. -/
theorem channelR (mode : s ≠ .nc) (valid : Valid s ex) {r : Rule} (fire : Fire s ex i r σ)
    (p : Fact TheoryTerm) (mem : p ∈ r.premises) (tag : p.name = "RespOOBchannel")
    (args : (p.inst E σ).args = [cls (packet (pub σ "idR") (fr σ "rr") (msg σ "pkR"))]) :
    Own s ex (rf 11) (sub σ "pkR") ∧
      ∀ {j τ}, Fire s ex j (rf 18) τ → nonce τ "ri" ≠ nonce σ "rr" := by
  obtain ⟨ep,found,ρ,k,_,send,same⟩ := fire.origin valid p mem
  have only : s.theory.producers "RespOOBchannel" = [(rf 22,(rf 22).conclusions[1]),
      (rf 24,(rf 24).conclusions[1])] := by cases s <;> first | contradiction | rfl
  rw [tag,only] at found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl | rfl
  · have eq : cls (packet (pub ρ "idR") (fr ρ "rr") (msg ρ "pkR")) =
        cls (packet (pub σ "idR") (fr σ "rr") (msg σ "pkR")) :=
      (List.cons.inj ((congrArg (fun f : Row => f.args) same).trans args)).1
    have parts := packetFields eq
    have made := readyR mode valid send (rf 22).premises[0] (.head _) rfl rfl
    constructor
    · unfold sub
      rw [← parts.1]
      exact made.1
    intro j τ recv
    unfold nonce
    rw [← parts.2]
    exact separate valid recv send (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.head _)))
      (by decide +kernel)
  · have eq : cls (packet (pub ρ "idR") (fr ρ "rr") (msg ρ "pkR")) =
        cls (packet (pub σ "idR") (fr σ "rr") (msg σ "pkR")) :=
      (List.cons.inj ((congrArg (fun f : Row => f.args) same).trans args)).1
    have parts := packetFields eq
    have made := readyR mode valid send (rf 24).premises[0] (.head _) rfl rfl
    constructor
    · unfold sub
      rw [← parts.1]
      exact made.1
    intro j τ recv
    unfold nonce
    rw [← parts.2]
    exact separate valid recv send (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.head _)))
      (by decide +kernel)

theorem nonzero {r : Rule} (fire : Fire s ex i r σ) (x : String) :
    nonce σ x ≠ cls (literal "0") := by
  obtain ⟨p,hp⟩ := fire.sorted ⟨x,.fresh⟩
  unfold nonce fr
  rw [hp]
  exact freshPublic _ _

end
end Bluetooth.Contents.OOB
