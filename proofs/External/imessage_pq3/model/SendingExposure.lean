import External.imessage_pq3.model.HistoricalDisclosure
import External.imessage_pq3.model.SendingDH

namespace iMessagePQ3.SendingExposure
open Tamarin.Semantics GroundExecution SessionIndex SignatureViews SignedPackets SendingRatchet ChainInterval RegisteredKeys
open SessionEvents (T R Q row)
open RatchetKeys (Material)
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

def Both (ex : Exe) (id me them own peer kem pk rk : Q) :=
  SendingDH.Exceptions ex id me them own peer ∧
  (KemUse.KeyDisclosure ex me them pk ∨ HistoricalDisclosure.Ancestor ex me them kem rk true)

private theorem fromRatchet {ex : Exe} (adm : T.Admits ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (k : Kind) {j τ} (issue : Execution.Fired T ex j k.send.rule τ)
    (quiet : IdentityKeys.Quiet ex.trace (cls (pub τ "Them")) j)
    (dh : RatchetDerivation.Input ex (cls (k.material valid issue).dh.term))
    (prev : RatchetDerivation.Input ex (cls (k.material valid issue).previous.term))
    (kem : RatchetDerivation.Input ex (cls (k.material valid issue).kem.term)) :
    Both ex (cls (fr τ "id")) (cls (pub τ "Me")) (cls (pub τ "Them"))
      (cls (secret k.send 0 τ)) (cls (secret k.send 1 τ)) (cls (secret k.send 2 τ)) (cls (secret k.send 3 τ)) (cls (secret k.send 4 τ)) := by
  refine ⟨SendingDH.compromise adm valid k issue quiet dh,?_⟩
  cases k with
  | initial => exact HistoricalDisclosure.current adm valid .firstSend issue quiet kem prev
  | withKem => exact HistoricalDisclosure.current adm valid .newSend issue quiet kem prev
  | withoutKem => exact HistoricalDisclosure.current adm valid .keepSend issue quiet kem prev

theorem resolve {ex : Exe} (adm : T.Admits ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (s : Send) {i σ} (send : Execution.Fired T ex i s.rule σ)
    (quiet : IdentityKeys.Quiet ex.trace (cls (pub σ "Them")) i)
    {u ρ} (use : Execution.Fired T ex u rules[40] ρ) (key : cls (msg ρ "x1") = cls ((Step.send s).chain.inst σ)) :
    Logged ex (cls (pub σ "Me")) (cls (pub σ "Them")) (cls ((Step.send s).chain.inst σ)) ∨
    Both ex (cls (fr σ "id")) (cls (pub σ "Me")) (cls (pub σ "Them"))
      (cls (secret s 0 σ)) (cls (secret s 1 σ)) (cls (secret s 2 σ)) (cls (secret s 3 σ)) (cls (secret s 4 σ)) := by
  have bound := ChainOwners.participants valid (.send s) send
  rcases ChainHalf.resolve valid bound use key with logged | ⟨m,root,seg,v,ν,project,seed⟩
  · exact Or.inl logged
  obtain ⟨k,j,τ,le,issue,fields⟩ := SendingRatchet.origin valid s send
  simp only [frame,List.cons.injEq,and_true] at fields
  obtain ⟨id,me,them,own,peer,kem,pk,rk⟩ := fields
  let n := k.material valid issue
  have roots : cls (RatchetKeys.left n.seed).term = cls (RatchetKeys.left m.seed).term := by
    rw [← SendingRatchet.root valid k issue]
    exact rk.trans root
  have seeds : cls n.seed.term = cls m.seed.term := TamarinDyLean.free_application_argument AuthenticatedPacket.ok
    (f := "prefix") (xs := [n.seed.term]) (ys := [m.seed.term]) (by decide +kernel)
    (by decide : T.sig.hasSym "prefix" 1 = true) (by decide : T.sig.hasSym "prefix" 1 = true) roots 0 rfl rfl n.seed.built m.seed.built
  rcases RatchetDerivation.used valid k issue n rfl project (seed.trans seeds.symm) with ⟨dh,prev,salt⟩ | logged
  · have earlier : IdentityKeys.Quiet ex.trace (cls (pub τ "Them")) j := by
      rw [them]
      exact fun t before => quiet t (Std.lt_of_lt_of_le before (Rat.natCast_le_natCast.mpr (Nat.succ_le_succ le)))
    have compromise := fromRatchet adm valid k issue earlier dh prev salt
    rw [id,me,them,own,peer,kem,pk,rk] at compromise
    exact Or.inr compromise
  · obtain ⟨_,w,μ,leak,ck,phase,b,β,gen,who,field⟩ := logged
    have issued := ChainOwners.participants valid phase gen
    have half : cls (msg μ "ck") = cls (RatchetKeys.right m.seed).term :=
      ck.trans (Msg.cls_eq_iff.mpr (EqE.cong "suffix" [] [] (Msg.cls_eq_iff.mp seeds)))
    have owner := issued.rootOwner bound ((issued.rootOfHalf m (field.symm.trans half)).trans root.symm)
    exact Or.inl ⟨w,μ,leak,who ▸ owner,half ▸ seg⟩

end iMessagePQ3.SendingExposure
