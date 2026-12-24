import External.imessage_pq3.model.SendingRatchet
import External.imessage_pq3.model.SeedOrigin

namespace iMessagePQ3.RatchetInputs
open Tamarin.Semantics GroundExecution SessionIndex SignatureViews SendingRatchet
open SessionEvents (T R Q row)
open RatchetKeys (Material V)
open SeedOrigin (Untagged)
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

/-- All public sending ratchets either set a fresh KEM input or use the zero
sentinel. Their previous root is a prefix or the initial zero sentinel. -/
inductive Salt : Q → Prop where
  | zero : Salt (cls (lit "0"))
  | fresh (n : Nat) : Salt (cls (.fresh n))
  | previous (seed : M) : Salt (cls (.app "prefix" [seed]))

theorem Salt.untagged {s} (salt : Salt s) : Untagged s := by
  intro tag mem
  cases salt with
  | zero =>
    intro eq
    have vals := AuthenticatedPacket.ok.respects TamarinDyLean.inj_id eq
    change TamarinDyLean.vl T.sig id (.pub "0".toUTF8) = TamarinDyLean.vl T.sig id (.pub tag.toUTF8) at vals
    rw [TamarinDyLean.vl_pub,TamarinDyLean.vl_pub] at vals
    have bytes := TamarinDyLean.pvOf_inj vals
    change tag ∈ ["msg_key","msg_key_ind","chain_key"] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> revert bytes <;> decide
  | fresh n => exact TamarinDyLean.fresh_ne_public AuthenticatedPacket.ok n _
  | previous seed => exact Ne.symm (TamarinDyLean.public_ne_constructor AuthenticatedPacket.ok _ (f := "prefix")
      (by decide +kernel) [seed] (by decide : T.sig.hasSym "prefix" 1 = true))

theorem Salt.notPair {s} (salt : Salt s) (x y : M) : s ≠ cls (pair x y) := by
  cases salt with
  | zero =>
    exact TamarinDyLean.public_ne_constructor AuthenticatedPacket.ok _ (f := "pair") (by decide +kernel) [x,y]
      (by decide : T.sig.hasSym "pair" 2 = true)
  | fresh n =>
    exact TamarinDyLean.fresh_ne_constructor AuthenticatedPacket.ok n (f := "pair") (by decide +kernel) [x,y]
      (by decide : T.sig.hasSym "pair" 2 = true)
  | previous seed =>
    intro eq
    have heads := (TamarinDyLean.free_application_fields AuthenticatedPacket.ok (f := "prefix") (g := "pair")
      (xs := [seed]) (ys := [x,y]) (by decide +kernel) (by decide +kernel)
      (by decide : T.sig.hasSym "prefix" 1 = true) (by decide : T.sig.hasSym "pair" 2 = true) eq).1
    exact (by decide : "prefix" ≠ "pair") heads

theorem salts {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (k : Kind) {i σ}
    (issue : Execution.Fired T ex i k.send.rule σ) :
    Salt (cls (k.material valid issue).kem.term) ∧ Salt (cls (k.material valid issue).previous.term) := by
  have fresh : Salt (cls (fr σ "kemSS")) := by
    obtain ⟨n,raw⟩ := (show ∃ n, fr σ "kemSS" = .fresh n from issue.sorted ⟨"kemSS",.fresh⟩)
    rw [raw]; exact .fresh n
  cases k with
  | initial => exact ⟨fresh,.zero⟩
  | withKem =>
    obtain ⟨m,eq⟩ := ChainOwners.sessionRoot (issue.firingAt valid) R[18].premises[4] (List.getElem_mem ..) rfl
    change cls (msg σ "rootKey") = cls (RatchetKeys.left m.seed).term at eq
    exact ⟨fresh,eq ▸ Salt.previous m.seed.term⟩
  | withoutKem =>
    obtain ⟨m,eq⟩ := ChainOwners.sessionRoot (issue.firingAt valid) R[19].premises[3] (List.getElem_mem ..) rfl
    change cls (msg σ "rootKey") = cls (RatchetKeys.left m.seed).term at eq
    exact ⟨.zero,eq ▸ Salt.previous m.seed.term⟩

theorem contextUntagged {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (k : Kind) {i σ}
    (issue : Execution.Fired T ex i k.send.rule σ) : Untagged (cls (k.material valid issue).context.term) := by
  have paired : ∃ a b : M, (k.material valid issue).context.term = pair a b := by cases k <;> exact ⟨_,_,rfl⟩
  obtain ⟨a,b,eq⟩ := paired
  intro s _
  rw [eq]
  exact Ne.symm (TamarinDyLean.public_ne_constructor AuthenticatedPacket.ok _ (f := "pair") (by decide +kernel) [a,b]
    (by decide : T.sig.hasSym "pair" 2 = true))

end iMessagePQ3.RatchetInputs
