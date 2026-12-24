import External.imessage_pq3.model.SendingRatchet
import External.imessage_pq3.model.PacketAgreement

namespace iMessagePQ3.PeerShares
open Tamarin.Semantics GroundExecution CausalPredecessor SessionIndex SignatureViews SignedPackets SendingRatchet
open SessionEvents (T R Q row)
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

inductive Issuer where | registration | ephemeral (kind : Kind)
def Issuer.rule : Issuer → Rule | .registration => R[2] | .ephemeral k => k.send.rule
def Issuer.secret : Issuer → String | .registration => "preKey" | .ephemeral _ => "ecdhSk"
def Issuer.owner : Issuer → String | .registration => "A" | .ephemeral _ => "Me"
def Issuer.slot : Issuer → Nat | .registration => 1 | .ephemeral .initial => 5 | .ephemeral .withKem | .ephemeral .withoutKem => 0
abbrev share (x : M) : M := .app "exp" [lit "g",x]
def Made (ex : Exe) (owner pk : Q) :=
  ∃ h : Issuer, ∃ i σ, Execution.Fired T ex i h.rule σ ∧ cls (pub σ h.owner) = owner ∧ cls (share (fr σ h.secret)) = pk

private theorem initial {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (issue : Execution.Fired T ex i R[12] σ) : Made ex (cls (pub σ "Them")) (cls (msg σ "theirEcdhPk")) := by
  let fields : List TermProjection := [⟨"IDSQuery",false,[.arg 0,.arg 2]⟩,⟨"IDSClientData",true,[.arg 0,.arg 1]⟩]
  obtain ⟨ep,he,τ,j,_,registered,eq⟩ := StateProvenance.originIn fields [(R[2],R[2].conclusions[8])]
    (by decide +kernel) valid issue R[12].premises[3] (List.getElem_mem ..)
    (k := [cls (pub σ "Them"),cls (msg σ "theirEcdhPk")]) rfl
  obtain rfl := List.mem_singleton.mp he
  have data := Option.some.inj eq
  change [cls (pub τ "A"),cls (share (fr τ "preKey"))] = [_,_] at data
  exact ⟨.registration,j,τ,registered,(List.cons.inj data).1,(List.cons.inj (List.cons.inj data).2).1⟩

private theorem receipt {ex : Exe} (adm : T.Admits ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i σ} (k : Receive) (recv : Execution.Fired T ex i k.rule σ) (quiet : IdentityKeys.Quiet ex.trace (cls (pub σ "Them")) i) :
    Made ex (cls (pub σ "Them")) (cls (msg σ "theirEcdhPk")) := by
  obtain ⟨s,ρ,u,_,sent,body⟩ := AuthenticatedPacket.fromSend adm valid k recv quiet
  obtain ⟨h,j,τ,_,reg,eq⟩ := SendingRatchet.origin valid s sent
  have owner : cls (pub τ "Me") = cls (pub ρ "Me") := Option.some.inj (congrArg (fun xs : List Q => xs[1]?) eq)
  have ownShare : cls (secret h.send 0 τ) = cls (secret s 0 ρ) := Option.some.inj (congrArg (fun xs : List Q => xs[3]?) eq)
  have sender := (PacketAgreement.matching adm valid s k sent recv body).sender
  have shareEq := PacketAgreement.peerShare body
  have src : secret h.send 0 τ = share (fr τ "ecdhSk") := by cases h <;> rfl
  have use : secret s 0 ρ = share (fr ρ "ecdhSk") := by cases s <;> rfl
  rw [src,use] at ownShare
  exact ⟨.ephemeral h,j,τ,reg,owner.trans sender,ownShare.trans shareEq⟩

private theorem prior {ex : Exe} (adm : T.Admits ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i r σ} (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    (name : p.name = "Session") (side : (p.inst E σ).args[2]? = some (cls (lit "R")))
    (owner : (p.inst E σ).args[6]? = some (cls (pub σ "Them")))
    (peer : (p.inst E σ).args[8]? = some (cls (msg σ "theirEcdhPk")))
    (quiet : IdentityKeys.Quiet ex.trace (cls (pub σ "Them")) i) :
    Made ex (cls (pub σ "Them")) (cls (msg σ "theirEcdhPk")) := by
  obtain ⟨ep,he,τ,j,lt,src,data⟩ := fire.origin valid p mem
  rw [name] at he
  change ep ∈ [(R[12],R[12].conclusions[1]),(R[13],R[13].conclusions[1]),(R[14],R[14].conclusions[0]),(R[15],R[15].conclusions[0]),(R[18],R[18].conclusions[1]),(R[19],R[19].conclusions[1]),(R[20],R[20].conclusions[0]),(R[21],R[21].conclusions[0])] at he
  have sideEq := (field data 2).trans side
  have ownerEq := (field data 6).trans owner
  have peerEq := (field data 8).trans peer
  have diff : cls (lit "S") ≠ cls (lit "R") := by
    intro e
    have vals := AuthenticatedPacket.ok.respects TamarinDyLean.inj_id e
    simp only [lit,TamarinDyLean.vl_pub] at vals
    exact (by decide : "S".toUTF8 ≠ "R".toUTF8) (TamarinDyLean.pvOf_inj vals)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact (diff (Option.some.inj sideEq)).elim | skip
  all_goals
    have who : cls (pub τ "Them") = cls (pub σ "Them") := Option.some.inj ownerEq
    have pk : cls (msg τ "theirEcdhPk") = cls (msg σ "theirEcdhPk") := Option.some.inj peerEq
    have earlier : IdentityKeys.Quiet ex.trace (cls (pub τ "Them")) j := by
      rw [who]
      exact fun t before => quiet t (Std.lt_trans before (Rat.natCast_lt_natCast.mpr (Nat.succ_lt_succ lt)))
    rw [← who,← pk]
  · exact receipt adm valid .start src earlier
  · exact receipt adm valid .symmetric src earlier
  · exact receipt adm valid .withoutKem src earlier
  · exact receipt adm valid .withKem src earlier

theorem peer {ex : Exe} (adm : T.Admits ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i σ} (k : Kind) (issue : Execution.Fired T ex i k.send.rule σ) (quiet : IdentityKeys.Quiet ex.trace (cls (pub σ "Them")) i) :
    Made ex (cls (pub σ "Them")) (cls (msg σ "theirEcdhPk")) := by
  cases k with
  | initial => exact initial valid issue
  | withKem => exact prior adm valid issue R[18].premises[4] (List.getElem_mem ..) rfl rfl rfl rfl quiet
  | withoutKem => exact prior adm valid issue R[19].premises[3] (List.getElem_mem ..) rfl rfl rfl rfl quiet

end iMessagePQ3.PeerShares
