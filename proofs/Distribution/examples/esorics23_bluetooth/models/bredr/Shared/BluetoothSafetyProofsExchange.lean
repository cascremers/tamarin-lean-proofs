import Distribution.examples.esorics23_bluetooth.models.bredr.Shared.BluetoothSafetyProofsTransport

namespace Bluetooth.Contents.OOB
open Tamarin.Semantics
noncomputable section

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {s : Reading} {ex : Ex} {i j : Nat} {σ τ : GS}

/-- A completed exchange retains the local key derivation. If the role
receives out-of-band data, its peer point was created by the other role. -/
def Accepted (s : Reading) (ex : Ex) (own peer : Rule) (sendOnly : Reading) (a b k u v : Q) :=
  Evidence s ex own a b k ∧ (s ≠ sendOnly → Own s ex peer b) ∧ u ≠ v

theorem transfer {own peer : Rule} {sendOnly : Reading} {a b k u v x y z w t : Q}
    (h : [a,b,k,u,v] = [x,y,z,w,t]) (orig : Accepted s ex own peer sendOnly a b k u v) :
    Accepted s ex own peer sendOnly x y z w t := by
  simp only [List.cons.injEq] at h
  obtain ⟨e1,e2,e3,e4,e5,_⟩ := h
  rw [← e1,← e2,← e3,← e4,← e5]
  exact orig

abbrev acceptedI (s : Reading) (ex : Ex) (σ : GS) :=
  Accepted s ex (rf 9) (rf 11) .output (sub σ "pkI") (sub σ "pkR")
    (sub σ "dh") (sub σ "ri") (sub σ "rr")

theorem exchangeI (mode : s ≠ .nc) (valid : Valid s ex) (fire : Fire s ex i (rf 20) σ) :
    acceptedI s ex σ := by
  obtain ⟨ep,found,ρ,k,_,send,same⟩ := fire.origin valid (rf 20).premises[0] (.head _)
  have only : s.theory.producers "InitDoneSecOOBexchange" =
      [(rf 16,(rf 16).conclusions[0]),(rf 17,(rf 17).conclusions[0]),(rf 19,(rf 19).conclusions[0])] := by
    cases s <;> first | contradiction | rfl
  change ep ∈ s.theory.producers "InitDoneSecOOBexchange" at found
  rw [only] at found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl | rfl | rfl
  · have made := readyI mode valid send (rf 16).premises[0] (.head _) rfl rfl
    have wait : s ≠ .output → Own s ex (rf 11) (sub ρ "pkR") := by
      intro diff
      obtain ⟨src,mem,_⟩ := send.origin valid (rf 16).premises[1] (.tail _ (.head _))
      have none : s.theory.producers "InitWaitOOBOutput" = [] := by
        cases s <;> first | contradiction | rfl
      change src ∈ s.theory.producers "InitWaitOOBOutput" at mem
      rw [none] at mem
      contradiction
    exact transfer (congrArg (fun f : Row => f.args.drop 4) same) ⟨made,wait,nonzero send "ri"⟩
  · have made := readyI mode valid send (rf 17).premises[0] (.head _) rfl rfl
    have received := channelR mode valid send (rf 17).premises[2] (.tail _ (.tail _ (.head _))) rfl rfl
    exact transfer (congrArg (fun f : Row => f.args.drop 4) same)
      ⟨made,fun _ => received.1,Ne.symm (nonzero send "rr")⟩
  · obtain ⟨j,τ,out,h⟩ := source valid send (rf 19).premises[0] (.head _) (rf 18) (rf 18).conclusions[0]
      (by cases s <;> first | contradiction | rfl)
    have made := readyI mode valid out (rf 18).premises[0] (.head _) rfl rfl
    have localKey : Evidence s ex (rf 9) (sub ρ "pkI") (sub ρ "pkR") (sub ρ "dh") :=
      moveEvidence (congrArg takeFields h) made
    have received := channelR mode valid send (rf 19).premises[1] (.tail _ (.head _)) rfl rfl
    have nonceEq : nonce τ "ri" = nonce ρ "ri" := Option.some.inj (congrArg (·[7]?) h)
    have apart := received.2 out
    rw [nonceEq] at apart
    exact transfer (congrArg (fun f : Row => f.args.drop 4) same) ⟨localKey,fun _ => received.1,apart⟩

abbrev acceptedR (s : Reading) (ex : Ex) (σ : GS) :=
  Accepted s ex (rf 11) (rf 9) .input (sub σ "pkR") (sub σ "pkI")
    (sub σ "dh") (sub σ "rr") (sub σ "ri")

theorem exchangeR (mode : s ≠ .nc) (valid : Valid s ex) (fire : Fire s ex i (rf 26) σ) :
    acceptedR s ex σ := by
  obtain ⟨ep,found,ρ,k,_,send,same⟩ := fire.origin valid (rf 26).premises[0] (.head _)
  have only : s.theory.producers "RespDoneSecOOBexchange" =
      [(rf 22,(rf 22).conclusions[0]),(rf 23,(rf 23).conclusions[0]),(rf 25,(rf 25).conclusions[0])] := by
    cases s <;> first | contradiction | rfl
  change ep ∈ s.theory.producers "RespDoneSecOOBexchange" at found
  rw [only] at found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl | rfl | rfl
  · have made := readyR mode valid send (rf 22).premises[0] (.head _) rfl rfl
    have wait : s ≠ .input → Own s ex (rf 9) (sub ρ "pkI") := by
      intro diff
      obtain ⟨src,mem,_⟩ := send.origin valid (rf 22).premises[1] (.tail _ (.head _))
      have none : s.theory.producers "RespWaitOOBOutput" = [] := by
        cases s <;> first | contradiction | rfl
      change src ∈ s.theory.producers "RespWaitOOBOutput" at mem
      rw [none] at mem
      contradiction
    exact transfer (congrArg (fun f : Row => f.args.drop 4) same) ⟨made,wait,nonzero send "rr"⟩
  · have made := readyR mode valid send (rf 23).premises[0] (.head _) rfl rfl
    have received := channelI mode valid send (rf 23).premises[2] (.tail _ (.tail _ (.head _))) rfl rfl
    exact transfer (congrArg (fun f : Row => f.args.drop 4) same)
      ⟨made,fun _ => received.1,Ne.symm (nonzero send "ri")⟩
  · obtain ⟨j,τ,out,h⟩ := source valid send (rf 25).premises[0] (.head _) (rf 24) (rf 24).conclusions[0]
      (by cases s <;> first | contradiction | rfl)
    have made := readyR mode valid out (rf 24).premises[0] (.head _) rfl rfl
    have localKey : Evidence s ex (rf 11) (sub ρ "pkR") (sub ρ "pkI") (sub ρ "dh") :=
      moveEvidence (congrArg takeFields h) made
    have received := channelI mode valid send (rf 25).premises[1] (.tail _ (.head _)) rfl rfl
    have nonceEq : nonce τ "rr" = nonce ρ "rr" := Option.some.inj (congrArg (·[7]?) h)
    have apart := received.2 out
    rw [nonceEq] at apart
    exact transfer (congrArg (fun f : Row => f.args.drop 4) same) ⟨localKey,fun _ => received.1,apart⟩

abbrev checkedFields (args : List Q) := takeFields args ++ args.drop 9

theorem init (mode : s ≠ .nc) (valid : Valid s ex) (fire : Fire s ex i (rf 27) σ) :
    acceptedI s ex σ := by
  obtain ⟨_,ρ,a,h⟩ := source valid fire (rf 27).premises[0] (.head _) (rf 21) (rf 21).conclusions[0]
    (by cases s <;> first | contradiction | rfl)
  obtain ⟨_,τ,b,g⟩ := source valid a (rf 21).premises[0] (.head _) (rf 20) (rf 20).conclusions[0]
    (by cases s <;> first | contradiction | rfl)
  have eq := (congrArg (fun args => (args.drop 4).take 5) g).trans (congrArg checkedFields h)
  exact transfer eq (exchangeI mode valid b)

theorem resp (mode : s ≠ .nc) (valid : Valid s ex) (fire : Fire s ex i (rf 29) σ) :
    acceptedR s ex σ := by
  obtain ⟨_,ρ,a,h⟩ := source valid fire (rf 29).premises[0] (.head _) (rf 26) (rf 26).conclusions[2]
    (by cases s <;> first | contradiction | rfl)
  exact transfer (congrArg checkedFields h) (exchangeR mode valid a)

end
end Bluetooth.Contents.OOB
