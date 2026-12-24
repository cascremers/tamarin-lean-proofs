import Distribution.examples.accountability.masters_thesis_morio.OCSPS.OcspsResponderKey

namespace OCSPS.Accountability
open Tamarin.Semantics ConstructorOccurrence CausalPredecessor
open Classical
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

abbrev reportNo (found : Bool) := if found then 17 else 20
abbrev reportedStatus (found : Bool) (σ : GS) := if found then V σ "status.1" else lit "unkown"
abbrev Report (ex : Exe) (i : Nat) (c s t : C) := ∃ found j τ, j < i ∧ Fire ex j (ruleAt (reportNo found)) τ ∧
  Q (V τ "cert.1") = c ∧ Q (reportedStatus found τ) = s ∧ Q (F τ "t.1") = t

theorem origin {ex i σ} (ctx : Context ex) (fire : Fire ex i (ruleAt 29) σ) :
    Report ex i (Q (V σ "cert.2")) (Q (V σ "status.2")) (Q (F σ "t.2")) := by
  let k := V σ "pk_R.1"
  let m := body k (V σ "cert.2") (V σ "status.2") (F σ "t.2")
  have eq : Q (.app "verify_u" [V σ "resp_sig.1",m,k]) = Q truth := predicate 29 (by decide) ctx fire
  obtain ⟨x,d,sig,data,key⟩ := verified eq
  obtain ⟨j,τ,_,reader,carried⟩ := LocalStateHistory.earlier 27 29 [mv "pk_R.1"] ctx.valid fire (.head _) (by decide +kernel)
  have who : Q (ident (V τ "pk_R.1")) = Q d := (unary "id" ((carried _ (.head _)).trans key)).trans (owner d)
  have reg : Registered ex (Q d) := who ▸ roleLookup ctx reader
  have dirty := dirtyVariable (symbol := sigMark) (guard := exactArgs [Q x,Q (sk d)]) (σ := σ) (p := arg0 29)
    (t := .var (mv "resp_sig.1")) (v := mv "resp_sig.1") (args := [x,sk d]) (laws _ (.inr rfl) _) columns
    (by decide +kernel) (by decide +kernel) sig (decide_eq_true rfl)
  obtain ⟨ep,found,ρ,u,lt,made,hit⟩ := earlier sigMark _ _ columns ctx.valid fire (arg0 29) (.head _) dirty
  change ep ∈ [(ruleAt 15,Site.variable (mv "status.1")),site sigMark 17,site sigMark 20,site sigMark 53,site sigMark 61,site sigMark 116] at found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (hit (cleanLiteral _ (.inr rfl) _ ctx made)).elim
  all_goals have fields := arguments_of_hit hit
  all_goals have signed := (List.cons.inj fields).1.trans data.symm
  all_goals have signer := (List.cons.inj (List.cons.inj fields).2).1
  · have values := pairParts (pairParts signed).2
    exact ⟨true,u,ρ,lt,made,values.1,pairParts values.2⟩
  · have values := pairParts (pairParts signed).2
    exact ⟨false,u,ρ,lt,made,values.1,pairParts values.2⟩
  · exact (different signed (some (.inr "pk")) (some (.inr "pair")) rfl rfl (by decide)).elim
  · have same : Q (P ρ "x.2") = Q d := skInjective signer
    exact (serverNotResponder ctx made (same ▸ reg)).elim
  · exact (keyHidden ctx made reg signer).elim

abbrev verdictNo (revoked : Bool) := if revoked then 39 else 35
abbrev statusNo (revoked : Bool) := if revoked then 37 else 33
abbrev result (revoked : Bool) := if revoked then "revoked" else "good"

theorem judgedReport {ex i σ} (revoked : Bool) (ctx : Context ex) (fire : Fire ex i (ruleAt (verdictNo revoked)) σ) :
    ∃ j τ, j < i ∧ Fire ex j (ruleAt 17) τ ∧ Q (V τ "cert.1") = Q (V σ "cert.2") ∧
      Q (V τ "status.1") = Q (lit (result revoked)) ∧ Q (F τ "t.1") = Q (F σ "t.2") := by
  let vars := [mv "cert.2",mv "status.2",fv "t.2"]
  obtain ⟨u,ρ,earlier,verifier,carried⟩ := LocalStateHistory.earlier 29 (verdictNo revoked) vars ctx.valid fire
    (by cases revoked <;> exact .head _) (by cases revoked <;> decide +kernel)
  obtain ⟨j,τ,before,checked,localEq⟩ := LocalStateHistory.earlier (statusNo revoked) (verdictNo revoked) [mv "status.2"] ctx.valid fire
    (by cases revoked <;> exact .head _) (by cases revoked <;> decide +kernel)
  have good : Q (V τ "status.2") = Q (lit (result revoked)) := by
    have eq := predicate (statusNo revoked) (by cases revoked <;> decide) ctx checked
    cases revoked <;> exact eq
  obtain ⟨mode,n,χ,lt,made,cert,stat,time⟩ := origin ctx verifier
  have matched : Q (reportedStatus mode χ) = Q (lit (result revoked)) :=
    ((stat.trans (carried _ (.tail _ (.head _)))).trans (localEq _ (.head _)).symm).trans good
  cases mode
  · cases revoked <;> exact (different matched (some (.inl "unkown".toUTF8)) _ rfl rfl (by decide +kernel)).elim
  · exact ⟨n,χ,by omega,made,cert.trans (carried _ (.head _)),matched,time.trans (carried _ (.tail _ (.tail _ (.head _))))⟩

end
end OCSPS.Accountability
