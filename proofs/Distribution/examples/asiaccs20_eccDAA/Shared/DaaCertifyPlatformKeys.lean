import Distribution.examples.asiaccs20_eccDAA.Shared.DaaCertifyCredentialChecks

namespace TPM_DAA_JoinCertify_with_fix_noBSN.JoinSecurity
open Tamarin.Semantics Unforgeable
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

abbrev Device (ex : Exe) (ps k : M) := ∃ i σ, Fire ex i R[4] σ ∧ P σ "PS" = ps ∧ ek (F σ "TPM_EK_Seed") = k
abbrev Created (ex : Exe) (ps k f : M) := ∃ i σ, Fire ex i R[11] σ ∧ P σ "PS" = ps ∧ ek (F σ "TPM_EK_Seed") = k ∧ F σ "f" = f
abbrev Enrolled (ex : Exe) (ps k f : M) := Device ex ps k ∧ Created ex ps k f

theorem oneEndorsement {H : Run} {ps k k'} (left : Device H.ex ps k) (right : Device H.ex ps k') : k = k' := by
  obtain ⟨i,σ,f,rfl,rfl⟩ := left
  obtain ⟨j,τ,g,id,rfl⟩ := right
  have act {l ρ} (step : Fire H.ex l R[4] ρ) : Act H.ex "TPM_Init" [P ρ "PS"] (tick l) := by
    change H.ex.trace.actionOccursAt ⟨"TPM_Init",false,[Q (P ρ "PS")]⟩ _
    rw [classNorm]
    exact (step.firingAt H.valid).action R[4].actions[0] (.head _)
  have both := act g
  rw [id] at both
  have built : (P σ "PS").Built deep.sig := by
    obtain ⟨p,h⟩ := f.sorted ⟨"PS",.pub⟩
    unfold P Pub; rw [h]; exact .pub _
  have eq := H.adm.2 deep.restrictions[3] (List.getElem_mem ..) H.θ H.sorted _ built (tick i) (tick j) ⟨act f,both⟩
  have same : i+1 = j+1 := by exact_mod_cast (show tick i = tick j from eq)
  obtain rfl := Nat.add_right_cancel same
  have seed := congrArg (fun gr : GroundRuleInstance FV PV E =>
    view ((gr.conclusions[1]?.map Fact.args).getD [] |>.getD 1 (Q (lit "missing")))) (f.same.symm.trans g.same)
  change F σ "TPM_EK_Seed" = F τ "TPM_EK_Seed" at seed
  rw [seed]

def endTag : M → PV
  | .app "pair" [_,tail] => endTag tail
  | .pub t => t
  | _ => ByteArray.empty

abbrev rhs (m : M) := atArg 1 m
abbrev lhs (m : M) := atArg 0 m
abbrev headerKey (str : M) := rhs (rhs (rhs str))
abbrev digestKey (digest : M) := headerKey (atArg 3 digest)
abbrev responseHash (m : M) := lhs (rhs m)
abbrev challengeKey (v : M) := digestKey (lhs (rhs v))
abbrev scalarF (s : M) := rhs (rhs s)
abbrev scalarH (s : M) := lhs (rhs s)

def channelInfo (ex : Exe) (from_ to_ m : M) : Prop :=
  let tag := endTag m
  if tag == "returnEK".toUTF8 then Device ex from_ (rhs (lhs m))
  else if tag == "createDAAKey".toUTF8 then Device ex to_ (lhs m)
  else if tag == "returnDAAKey".toUTF8 then ∃ k, Enrolled ex from_ k (lhs (lhs m))
  else if tag == "TPM2_Hash".toUTF8 then Device ex to_ (digestKey (lhs m))
  else if tag == "ret_TPM2_Hash".toUTF8 then Device ex from_ (digestKey (lhs (lhs m)))
  else if tag == "TPM2_Sign".toUTF8 then Device ex to_ (digestKey (lhs (lhs m)))
  else if tag == "ret_TPM2_Sign".toUTF8 then
    let s := responseHash m
    ∃ k, Created ex from_ k (scalarF s) ∧ Device ex from_ (challengeKey (scalarH s))
  else True

abbrev fourKey (q : M) := lhs (rhs q)
def platformInfo (ex : Exe) (name : String) (xs : List M) : Prop :=
  let v := fun i => xs.getD i (lit "missing")
  match name with
  | "In_S" | "Sec" | "Out_S" => channelInfo ex (v 0) (v 1) (v 2)
  | "TPM_EK_SEED" => Device ex (v 0) (ek (v 1))
  | "TPM_DAA_SK" => Enrolled ex (v 0) (v 1) (v 2)
  | "Host_State_01" => Device ex (v 0) (v 2)
  | "Host_State_02" | "Host_State_03" | "Host_State_05" | "Host_State_06" =>
    Enrolled ex (v 0) (v 2) (fourKey (v 3))
  | "Host_State_04" => Enrolled ex (v 0) (v 2) (fourKey (v 3)) ∧ Device ex (v 0) (headerKey (v 5))
  | _ => True

abbrev HasPlatform (ex : Exe) (p : GFact FV PV E) := platformInfo ex p.name (p.args.map view)
abbrev PlatformStep (H : Run) (r : Rule) := ∀ {i σ}, Fire H.ex i r σ →
  (∀ p ∈ r.premises, HasPlatform H.ex (p.inst E σ)) → ∀ q ∈ r.conclusions ++ r.actions, HasPlatform H.ex (q.inst E σ)

private theorem enrollment (H : Run) {r : Rule} (hr : r ∈ [R[0], R[1], R[2], R[3], R[4], R[5], R[6], R[7], R[8], R[9], R[10], R[11], R[12], R[13], R[14], R[15], R[16], R[17], R[18], R[19], R[20], R[21], R[22], R[23], R[24], R[25], R[26], R[27]]) : PlatformStep H r := by
  intro i σ f pre q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals repeat' first
    | exact (List.not_mem_nil h).elim
    | obtain rfl | h := List.mem_cons.mp h
    | exact True.intro
  · exact pre R[0].premises[0] (.head _)
  · exact pre R[1].premises[0] (.head _)
  · exact ⟨i,σ,f,rfl,rfl⟩
  · exact pre R[8].premises[1] (.tail _ (.head _))
  · exact pre R[10].premises[0] (.head _)
  · exact pre R[10].premises[0] (.head _)
  · exact ⟨_,pre _ (.head _),i,σ,f,rfl,rfl,rfl⟩
  · exact ⟨pre _ (.head _),i,σ,f,rfl,rfl,rfl⟩
  · obtain ⟨k,device,created⟩ := pre R[13].premises[0] (.head _)
    have other := pre R[13].premises[1] (.tail _ (.head _))
    exact ⟨other,oneEndorsement (H := H) device other ▸ created⟩
  · exact pre R[15].premises[1] (.tail _ (.head _))
  · have link := pre R[17].premises[2] (.tail _ (.tail _ (.head _)))
    exact ⟨link,link.1⟩
  · have link := pre _ (.tail _ (.head _))
    exact link.2
  · have link := pre _ (.tail _ (.head _))
    exact link.1
  · exact pre R[20].premises[0] (.head _)
  · exact pre R[21].premises[0] (.head _)
  · have keys := pre _ (.tail _ (.tail _ (.head _)))
    have msg := pre _ (.head _)
    change Device H.ex (P σ "PS") (digestKey (lhs (X σ "p_tpm"))) at msg
    exact ⟨_,keys.2,msg⟩
  · exact pre R[25].premises[1] (.tail _ (.head _))

private theorem otherRules (H : Run) {r : Rule} (hr : r ∈ [R[28], R[29], R[30], R[31], R[32], R[33], R[34], R[35], R[36], R[37], R[38], R[39], R[40], R[41], R[42], R[43], R[44], R[45], R[46], R[47], R[48], R[49], R[50], R[51], R[52], R[53], R[54], R[55], R[56], R[57], R[58], R[59], R[60], R[61], R[62], R[63], R[64], R[65], R[66], R[67], R[68], R[69], R[70], R[71], R[72], R[73], R[74], R[75], R[76], R[77], R[78], R[79], R[80], R[81], R[82], R[83], R[84], R[85], R[86], R[87], R[88], R[89], R[90], R[91], R[92], R[93], R[94], R[95], R[96], R[97], R[98], freshRule]) : PlatformStep H r := by
  intro i σ f pre q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals repeat' first
    | exact (List.not_mem_nil h).elim
    | obtain rfl | h := List.mem_cons.mp h
    | exact True.intro

theorem platformPremises (H : Run) {i σ r} (fire : Fire H.ex i r σ) : ∀ p ∈ r.premises, HasPlatform H.ex (p.inst E σ) := by
  apply fire.premise_invariant H.valid
  intro j s τ g hs
  change s ∈ ([R[0], R[1], R[2], R[3], R[4], R[5], R[6], R[7], R[8], R[9], R[10], R[11], R[12], R[13], R[14], R[15], R[16], R[17], R[18], R[19], R[20], R[21], R[22], R[23], R[24], R[25], R[26], R[27]] ++ [R[28], R[29], R[30], R[31], R[32], R[33], R[34], R[35], R[36], R[37], R[38], R[39], R[40], R[41], R[42], R[43], R[44], R[45], R[46], R[47], R[48], R[49], R[50], R[51], R[52], R[53], R[54], R[55], R[56], R[57], R[58], R[59], R[60], R[61], R[62], R[63], R[64], R[65], R[66], R[67], R[68], R[69], R[70], R[71], R[72], R[73], R[74], R[75], R[76], R[77], R[78], R[79], R[80], R[81], R[82], R[83], R[84], R[85], R[86], R[87], R[88], R[89], R[90], R[91], R[92], R[93], R[94], R[95], R[96], R[97], R[98], freshRule]) at hs
  rcases List.mem_append.mp hs with h|h
  · exact enrollment H h g
  · exact otherRules H h g

end
end TPM_DAA_JoinCertify_with_fix_noBSN.JoinSecurity
