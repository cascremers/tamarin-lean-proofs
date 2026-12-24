import External.tls13_draft21.Shared.Authentication.Authentication

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace TLS13Draft21.Release
open Tamarin.Semantics Marks Credentials
open Transcript (join)

def Sources (T : Theory) := (theory T).producers "SecretPSK" =
  [(R[38],R[38].conclusions[2]),(R[38],R[38].conclusions[3]),
   (R[39],R[39].conclusions[3]),(R[40],R[40].conclusions[3])]

abbrev leaked (ex : Exe) (owner key : Q) (t : Rat) :=
  ex.trace.actionOccursAt (row "RevealPSK" [owner,key]) t

abbrev raw (σ : Sub) : M :=
  .app "Expand" [v σ "ms",pair (.pub "rms".toUTF8) (.app "h" [v σ "messages"]),.pub "32".toUTF8]

/-- Every released non-fresh PSK belongs to a previous handshake of the
releasing actor. Retain the issue time and the precise key expression. -/
theorem source {T : Theory} {ex : Exe} (check : Sources T) (valid : Valid T ex)
    {i σ} (fire : Fired T ex i R[52] σ) :
    (∃ n, cls (v σ "res_psk") = cls (.fresh n)) ∨
    ∃ (e : Tickets.Entry Q) (τ : Sub), Tickets.Prior ex.trace (tick i) e ∧
      cls (v σ "res_psk") = cls (raw τ) ∧ e.key = cls (raw τ) ∧
      leaked ex e.actor e.key (tick i) := by
  obtain ⟨ep,he,τ,j,lt,made,eq⟩ := fire.origin valid R[52].premises[0] (List.getElem_mem ..)
  change ep ∈ (theory T).producers "SecretPSK" at he
  rw [show (theory T).producers "SecretPSK" = _ from check] at he
  have seen : leaked ex (cls (pub σ "A")) (cls (v σ "res_psk")) (tick i) :=
    (fire.firingAt valid).action R[52].actions[0] (List.getElem_mem ..)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · obtain ⟨n,h⟩ := made.sorted ⟨"res_psk",.fresh⟩
    exact .inl ⟨n,(Option.some.inj (col eq 1)).symm.trans (congrArg cls h)⟩
  · obtain ⟨n,h⟩ := made.sorted ⟨"res_psk",.fresh⟩
    exact .inl ⟨n,(Option.some.inj (col eq 1)).symm.trans (congrArg cls h)⟩
  · have key : cls (v σ "res_psk") = cls (raw τ) := (Option.some.inj (col eq 1)).symm
    have name : cls (pub σ "A") = cls (pub τ "S") := (Option.some.inj (col eq 0)).symm
    rw [key,name] at seen
    refine .inr ⟨⟨cls (pub τ "S"),cls (pub τ "C"),lit "server",cls (raw τ),cls (v τ "p_auth_status")⟩,
      τ,⟨cls (fresh τ "tid"),cls (v τ "p_hs"),cls (v τ "p_messages"),_,?_,Tickets.earlier lt⟩,key,rfl,seen⟩
    simp only [Tickets.record,← Transcript.make]
    exact (made.firingAt valid).action R[39].actions[2] (List.getElem_mem ..)
  · have key : cls (v σ "res_psk") = cls (raw τ) := (Option.some.inj (col eq 1)).symm
    have name : cls (pub σ "A") = cls (pub τ "C") := (Option.some.inj (col eq 0)).symm
    rw [key,name] at seen
    refine .inr ⟨⟨cls (pub τ "C"),cls (pub τ "S"),lit "client",cls (raw τ),cls (v τ "p_auth_status")⟩,
      τ,⟨cls (fresh τ "tid"),cls (v τ "p_hs"),cls (v τ "p_messages"),_,?_,Tickets.earlier lt⟩,key,rfl,seen⟩
    simp only [Tickets.record,← Transcript.make]
    exact (made.firingAt valid).action R[40].actions[2] (List.getElem_mem ..)

#tamarin_check_axioms source
end TLS13Draft21.Release
