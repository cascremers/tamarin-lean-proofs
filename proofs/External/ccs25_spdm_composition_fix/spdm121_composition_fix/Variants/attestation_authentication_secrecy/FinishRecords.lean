import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.FinishMacOrigins

namespace composition_spdm_fix.FinishRecords
open Tamarin.Semantics GroundExecution Options DHKeys ExchangeSecret FinishMacOrigins TamarinDyLean.Transcript
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
abbrev recv (n : Nat) := ((R[n]?.bind fun r => r.premises[2]?).bind fun a => a.args[0]?).getD (.pub "")
abbrev body (r : Nat) := Signatures.argument ((args (send r))[0]!) 0
abbrev expected (r : Nat) := ((R[r]?.bind fun rule => rule.actions[if r = 44 then 15 else if r = 58 then 14 else if r = 59 then 10 else 9]?).bind fun a => a.args[if r = 44 || r = 58 then 0 else 1]?).getD (.pub "")
abbrev getField (t : TheoryTerm) (s : String) := ((Pattern.read t).fields.lookup s).getD (.pub "")
theorem binary (f : String) {a b c d : Message} (h : cls a = cls c) (k : cls b = cls d) :
    cls (.app f [a,b]) = cls (.app f [c,d]) :=
  TamarinDyLean.cls_app_congr f [] [a,b] [c,d] (by simp only [List.map_cons,List.map_nil,List.cons.injEq]; exact ⟨h,k,True.intro⟩)

abbrev sentBag (n : Nat) := if n = 41 then Signatures.tail 2 (body n) else Signatures.argument (Signatures.tail 2 (body n)) 0
abbrev recvBag (n : Nat) := if n = 42 then Signatures.tail 2 (expected n) else Signatures.argument (Signatures.tail 2 (expected n)) 0

theorem match42 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i j σ τ}
    (accept : Execution.Fired T ex i R[42] σ) (sent : Execution.Fired T ex j R[41] τ)
    (whole : cls ((body 41).inst τ) = cls ((expected 42).inst σ))
    (mac : values (send 41) τ = values (recv 42) σ) :
    cls (R[41].actions[6].args[4].inst τ) = cls (R[42].actions[6].args[5].inst σ) := by
  let a := sentBag 41
  let b := R[41].actions[6].args[4]
  let c := recvBag 42
  let d := R[42].actions[6].args[5]
  have bags : Msg.cls E (a.inst τ) = Msg.cls E (c.inst σ) := (parts (parts whole).2).2
  have prior := invariant Transcripts.laws tags "KeyExchangeInit" "KETranscriptI" 8 (by decide +kernel)
    (q := cls (R[42].actions[4].args[0].inst σ)) ⟨ex,valid,rfl⟩ ((accept.firingAt valid).action R[42].actions[4] (List.getElem_mem ..))
  have record := Pattern.replace_sound Transcripts.laws (a := R[42].actions[4].args[0]) (b := c) (by decide +kernel) σ accept.sorted prior
  have x := Pattern.field_mem Transcripts.laws τ sent.sorted a rfl (by decide +kernel) "Finish_Rsp" (getField a "Finish_Rsp") (by decide +kernel) (by decide +kernel)
  have y := Pattern.field_mem Transcripts.laws σ accept.sorted c rfl (by decide +kernel) "Finish_Rsp" (getField c "Finish_Rsp") (by decide +kernel) (by decide +kernel)
  rw [bags] at x
  have before := Pattern.field_eq Transcripts.laws (by decide : tags.Nodup) record x y
  have version : cls (v τ "version") = cls (v σ "version") := (parts before).1
  have macClass := TamarinDyLean.cls_app_congr "hmac" [] (((args (send 41)).map (Term.inst τ)))
    (((args (recv 42)).map (Term.inst σ))) (by simpa only [List.map_map,Function.comp_def] using mac)
  have after : cls ((getField b "Finish_Rsp").inst τ) = cls ((getField d "Finish_Rsp").inst σ) := by
    apply binary "pair" rfl
    apply binary "pair" version
    exact macClass
  exact Pattern.edit_congr Transcripts.laws sent.sorted accept.sorted (a := a) (b := b) (c := c) (d := d)
    (k := "Finish_Rsp") (x := getField a "Finish_Rsp") (y := getField b "Finish_Rsp") (u := getField c "Finish_Rsp") (v := getField d "Finish_Rsp")
    (by decide +kernel) (by decide +kernel) (by decide +kernel) bags before after

theorem match44 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i j σ τ}
    (accept : Execution.Fired T ex i R[44] σ) (sent : Execution.Fired T ex j R[43] τ)
    (whole : cls ((body 43).inst τ) = cls ((expected 44).inst σ))
    (mac : values (send 43) τ = values (recv 44) σ) :
    cls (R[43].actions[6].args[5].inst τ) = cls (R[44].actions[9].args[5].inst σ) := by
  let a := sentBag 43
  let b := R[43].actions[6].args[5]
  let c := recvBag 44
  let d := R[44].actions[9].args[5]
  have bags : Msg.cls E (a.inst τ) = Msg.cls E (c.inst σ) := (parts (parts (parts whole).2).2).1
  have prior := invariant Transcripts.laws tags "KeyExchangeResp" "KETranscriptR" 8 (by decide +kernel)
    (q := cls (R[44].actions[5].args[0].inst σ)) ⟨ex,valid,rfl⟩ ((accept.firingAt valid).action R[44].actions[5] (List.getElem_mem ..))
  have record := Pattern.replace_sound Transcripts.laws (a := R[44].actions[5].args[0]) (b := c) (by decide +kernel) σ accept.sorted prior
  have x := Pattern.field_mem Transcripts.laws τ sent.sorted a rfl (by decide +kernel) "Finish" (getField a "Finish") (by decide +kernel) (by decide +kernel)
  have y := Pattern.field_mem Transcripts.laws σ accept.sorted c rfl (by decide +kernel) "Finish" (getField c "Finish") (by decide +kernel) (by decide +kernel)
  rw [bags] at x
  have before := Pattern.field_eq Transcripts.laws (by decide : tags.Nodup) record x y
  have version : cls (v τ "version") = cls (v σ "version") := (parts (parts before).2).1
  have macClass := TamarinDyLean.cls_app_congr "hmac" [] (((args (send 43)).map (Term.inst τ)))
    (((args (recv 44)).map (Term.inst σ))) (by simpa only [List.map_map,Function.comp_def] using mac)
  have after : cls ((getField b "Finish").inst τ) = cls ((getField d "Finish").inst σ) := by
    apply binary "pair" rfl
    apply binary "pair" version
    apply binary "pair" (parts (parts (parts (parts whole).2).2).2).2
    exact macClass
  exact Pattern.edit_congr Transcripts.laws sent.sorted accept.sorted (a := a) (b := b) (c := c) (d := d)
    (k := "Finish") (x := getField a "Finish") (y := getField b "Finish") (u := getField c "Finish") (v := getField d "Finish")
    (by decide +kernel) (by decide +kernel) (by decide +kernel) bags before after

theorem match45 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i j σ τ}
    (accept : Execution.Fired T ex i R[45] σ) (sent : Execution.Fired T ex j R[44] τ)
    (whole : cls ((body 44).inst τ) = cls ((expected 45).inst σ))
    (mac : values (send 44) τ = values (recv 45) σ) :
    cls (R[44].actions[8].args[5].inst τ) = cls (R[45].actions[5].args[5].inst σ) := by
  let a := sentBag 44
  let b := R[44].actions[8].args[5]
  let c := recvBag 45
  let d := R[45].actions[5].args[5]
  have bags : Msg.cls E (a.inst τ) = Msg.cls E (c.inst σ) := (parts (parts (parts whole).2).2).1
  have prior := invariant Transcripts.laws tags "KeyExchangeResp" "KETranscriptR" 8 (by decide +kernel)
    (q := cls (R[44].actions[5].args[0].inst τ)) ⟨ex,valid,rfl⟩ ((sent.firingAt valid).action R[44].actions[5] (List.getElem_mem ..))
  have record := Pattern.replace_sound Transcripts.laws (a := R[44].actions[5].args[0]) (b := a) (by decide +kernel) τ sent.sorted prior
  have x := Pattern.field_mem Transcripts.laws τ sent.sorted a rfl (by decide +kernel) "Finish_Rsp" (getField a "Finish_Rsp") (by decide +kernel) (by decide +kernel)
  have y := Pattern.field_mem Transcripts.laws σ accept.sorted c rfl (by decide +kernel) "Finish_Rsp" (getField c "Finish_Rsp") (by decide +kernel) (by decide +kernel)
  rw [← bags] at y
  have before := Pattern.field_eq Transcripts.laws (by decide : tags.Nodup) record x y
  have version : cls (v τ "version") = cls (v σ "version") := (parts (parts before).2).1
  have macClass := TamarinDyLean.cls_app_congr "hmac" [] (((args (send 44)).map (Term.inst τ)))
    (((args (recv 45)).map (Term.inst σ))) (by simpa only [List.map_map,Function.comp_def] using mac)
  have after : cls ((getField b "Finish_Rsp").inst τ) = cls ((getField d "Finish_Rsp").inst σ) := by
    apply binary "pair" rfl
    apply binary "pair" version
    exact macClass
  exact Pattern.edit_congr Transcripts.laws sent.sorted accept.sorted (a := a) (b := b) (c := c) (d := d)
    (k := "Finish_Rsp") (x := getField a "Finish_Rsp") (y := getField b "Finish_Rsp") (u := getField c "Finish_Rsp") (v := getField d "Finish_Rsp")
    (by decide +kernel) (by decide +kernel) (by decide +kernel) bags before after

theorem match58 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i j σ τ}
    (accept : Execution.Fired T ex i R[58] σ) (sent : Execution.Fired T ex j R[57] τ)
    (whole : cls ((body 57).inst τ) = cls ((expected 58).inst σ))
    (mac : values (send 57) τ = values (recv 58) σ) :
    cls (R[57].actions[6].args[5].inst τ) = cls (R[58].actions[8].args[5].inst σ) := by
  let a := sentBag 57
  let b := R[57].actions[6].args[5]
  let c := recvBag 58
  let d := R[58].actions[8].args[5]
  have bags : Msg.cls E (a.inst τ) = Msg.cls E (c.inst σ) := (parts (parts (parts whole).2).2).1
  have prior := invariant Transcripts.laws tags "KeyExchangeResp" "KETranscriptR" 8 (by decide +kernel)
    (q := cls (R[58].actions[5].args[0].inst σ)) ⟨ex,valid,rfl⟩ ((accept.firingAt valid).action R[58].actions[5] (List.getElem_mem ..))
  have record := Pattern.replace_sound Transcripts.laws (a := R[58].actions[5].args[0]) (b := c) (by decide +kernel) σ accept.sorted prior
  have x := Pattern.field_mem Transcripts.laws τ sent.sorted a rfl (by decide +kernel) "Finish" (getField a "Finish") (by decide +kernel) (by decide +kernel)
  have y := Pattern.field_mem Transcripts.laws σ accept.sorted c rfl (by decide +kernel) "Finish" (getField c "Finish") (by decide +kernel) (by decide +kernel)
  rw [bags] at x
  have before := Pattern.field_eq Transcripts.laws (by decide : tags.Nodup) record x y
  have version : cls (v τ "version") = cls (v σ "version") := (parts (parts before).2).1
  have macClass := TamarinDyLean.cls_app_congr "hmac" [] (((args (send 57)).map (Term.inst τ)))
    (((args (recv 58)).map (Term.inst σ))) (by simpa only [List.map_map,Function.comp_def] using mac)
  have after : cls ((getField b "Finish").inst τ) = cls ((getField d "Finish").inst σ) := by
    apply binary "pair" rfl
    apply binary "pair" version
    apply binary "pair" (parts (parts (parts (parts whole).2).2).2).2
    exact macClass
  exact Pattern.edit_congr Transcripts.laws sent.sorted accept.sorted (a := a) (b := b) (c := c) (d := d)
    (k := "Finish") (x := getField a "Finish") (y := getField b "Finish") (u := getField c "Finish") (v := getField d "Finish")
    (by decide +kernel) (by decide +kernel) (by decide +kernel) bags before after

theorem match59 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i j σ τ}
    (accept : Execution.Fired T ex i R[59] σ) (sent : Execution.Fired T ex j R[58] τ)
    (whole : cls ((body 58).inst τ) = cls ((expected 59).inst σ))
    (mac : values (send 58) τ = values (recv 59) σ) :
    cls (R[58].actions[7].args[5].inst τ) = cls (R[59].actions[5].args[5].inst σ) := by
  let a := sentBag 58
  let b := R[58].actions[7].args[5]
  let c := recvBag 59
  let d := R[59].actions[5].args[5]
  have bags : Msg.cls E (a.inst τ) = Msg.cls E (c.inst σ) := (parts (parts (parts whole).2).2).1
  have prior := invariant Transcripts.laws tags "KeyExchangeResp" "KETranscriptR" 8 (by decide +kernel)
    (q := cls (R[58].actions[5].args[0].inst τ)) ⟨ex,valid,rfl⟩ ((sent.firingAt valid).action R[58].actions[5] (List.getElem_mem ..))
  have record := Pattern.replace_sound Transcripts.laws (a := R[58].actions[5].args[0]) (b := a) (by decide +kernel) τ sent.sorted prior
  have x := Pattern.field_mem Transcripts.laws τ sent.sorted a rfl (by decide +kernel) "Finish_Rsp" (getField a "Finish_Rsp") (by decide +kernel) (by decide +kernel)
  have y := Pattern.field_mem Transcripts.laws σ accept.sorted c rfl (by decide +kernel) "Finish_Rsp" (getField c "Finish_Rsp") (by decide +kernel) (by decide +kernel)
  rw [← bags] at y
  have before := Pattern.field_eq Transcripts.laws (by decide : tags.Nodup) record x y
  have version : cls (v τ "version") = cls (v σ "version") := (parts (parts before).2).1
  have macClass := TamarinDyLean.cls_app_congr "hmac" [] (((args (send 58)).map (Term.inst τ)))
    (((args (recv 59)).map (Term.inst σ))) (by simpa only [List.map_map,Function.comp_def] using mac)
  have after : cls ((getField b "Finish_Rsp").inst τ) = cls ((getField d "Finish_Rsp").inst σ) := by
    apply binary "pair" rfl
    apply binary "pair" version
    exact macClass
  exact Pattern.edit_congr Transcripts.laws sent.sorted accept.sorted (a := a) (b := b) (c := c) (d := d)
    (k := "Finish_Rsp") (x := getField a "Finish_Rsp") (y := getField b "Finish_Rsp") (u := getField c "Finish_Rsp") (v := getField d "Finish_Rsp")
    (by decide +kernel) (by decide +kernel) (by decide +kernel) bags before after

end composition_spdm_fix.FinishRecords
