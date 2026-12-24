import Distribution.examples.asiaccs20_eccDAA.CERTIFY.TPM_DAA_JoinCertify_with_fix_noBSN.ReplayModel
import Distribution.examples.asiaccs20_eccDAA.CERTIFY.TPM_DAA_JoinCertify_with_fix_noBSN.Replay.oracle_correctness_no_verify

namespace TPM_DAA_JoinCertify_with_fix_noBSN.Replay.DifferentCredentials
open DY Tamarin

/-- Host_Randomise_Credentials in the honest transcript. -/
def bs68 : TamarinDyLean.Replay.Bindings :=
  [(⟨"PS", .pub⟩, .pub "$PS"),
   (⟨"AS", .pub⟩, .pub "$AS"),
   (⟨"TPM_EK_Seed", .fresh⟩, .fresh 10),
   (⟨"r", .msg⟩, .fresh 123),
   (⟨"y", .msg⟩, .fresh 1),
   (⟨"x", .msg⟩, .fresh 0),
   (⟨"Q", .msg⟩, .app "multp" [.fresh 38, .pub "P1"]),
   (⟨"l", .fresh⟩, .fresh 185)]
def i68 : transition.Input := ⟨.rule ⟨29, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs68, [145])⟩
def s68 : ExecTrace := runStep transition s67 i68
theorem r68 : s68.Reachable transition := reachable_step r67 i68
  (TamarinDyLean.Replay.wf sig Host_Randomise_Credentials.deep bs68 (by decide +kernel) (by native_decide))

/-- ChanOut_S in the honest transcript. -/
def bs69 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$AS"),
   (⟨"B", .pub⟩, .pub "$PS"),
   (⟨"x", .msg⟩, .app "pair" [.app "BSN" [.pub "bottom"], .app "pair" [.app "BSN" [.pub "bottom"], .app "pair" [.app "multp" [.fresh 185, TamarinDyLean.Replay.ground bs54 ⟨"B", .msg⟩], .pub "TPM2_Commit_rand"]]])]
def i69 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs69, [187, 17])⟩
def s69 : ExecTrace := runStep transition s68 i69
theorem r69 : s69.Reachable transition := reachable_step r68 i69
  (TamarinDyLean.Replay.wf sig ChanOut_S.deep bs69 (by decide +kernel) (by native_decide))

/-- ChanIn_S in the honest transcript. -/
def bs70 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$AS"),
   (⟨"B", .pub⟩, .pub "$PS"),
   (⟨"x", .msg⟩, TamarinDyLean.Replay.ground bs69 ⟨"x", .msg⟩)]
def i70 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs70, [191])⟩
def s70 : ExecTrace := runStep transition s69 i70
theorem r70 : s70.Reachable transition := reachable_step r69 i70
  (TamarinDyLean.Replay.wf sig ChanIn_S.deep bs70 (by decide +kernel) (by native_decide))

/-- TPM2_Commit_2 in the honest transcript. -/
def bs71 : TamarinDyLean.Replay.Bindings :=
  [(⟨"AS", .pub⟩, .pub "$AS"),
   (⟨"PS", .pub⟩, .pub "$PS"),
   (⟨"S", .msg⟩, .app "multp" [.fresh 185, TamarinDyLean.Replay.ground bs54 ⟨"B", .msg⟩]),
   (⟨"TPM_EK_Seed", .fresh⟩, .fresh 10),
   (⟨"f", .fresh⟩, .fresh 38),
   (⟨"cv1", .fresh⟩, .fresh 194),
   (⟨"r_cv1", .fresh⟩, .fresh 195)]
def i71 : transition.Input := ⟨.rule ⟨31, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs71, [193, 41])⟩
def s71 : ExecTrace := runStep transition s70 i71
theorem r71 : s71.Reachable transition := reachable_step r70 i71
  (TamarinDyLean.Replay.wf sig TPM2_Commit_2.deep bs71 (by decide +kernel) (by native_decide))

/-- Host_Store_Randomised_Credentials in the honest transcript. -/
def bs72 : TamarinDyLean.Replay.Bindings :=
  [(⟨"PS", .pub⟩, .pub "$PS"),
   (⟨"AS", .pub⟩, .pub "$AS"),
   (⟨"l", .fresh⟩, .fresh 185),
   (⟨"B", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"B", .msg⟩),
   (⟨"E", .msg⟩, .app "E_S" [.fresh 195, TamarinDyLean.Replay.ground bs71 ⟨"S", .msg⟩]),
   (⟨"cv1val", .msg⟩, .app "Nonce" [.fresh 194]),
   (⟨"TPM_EK_Seed", .fresh⟩, .fresh 10),
   (⟨"A", .msg⟩, .app "multp" [.fresh 123, .pub "P1"]),
   (⟨"C", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"C", .msg⟩),
   (⟨"D", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"D", .msg⟩)]
def i72 : transition.Input := ⟨.rule ⟨32, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs72, [197, 188])⟩
def s72 : ExecTrace := runStep transition s71 i72
theorem r72 : s72.Reachable transition := reachable_step r71 i72
  (TamarinDyLean.Replay.wf sig Host_Store_Randomised_Credentials.deep bs72 (by decide +kernel) (by native_decide))

/-- Create_Generic_DAA_Key in the honest transcript. -/
def bs73 : TamarinDyLean.Replay.Bindings :=
  [(⟨"PS", .pub⟩, .pub "$PS"),
   (⟨"aes_key", .msg⟩, .app "KDF_AES" [.fresh 9]),
   (⟨"g", .fresh⟩, .fresh 201),
   (⟨"genP", .fresh⟩, .fresh 202),
   (⟨"keyID", .fresh⟩, .fresh 203),
   (⟨"AS", .pub⟩, .pub "$AS")]
def i73 : transition.Input := ⟨.rule ⟨33, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs73, [12])⟩
def s73 : ExecTrace := runStep transition s72 i73
theorem r73 : s73.Reachable transition := reachable_step r72 i73
  (TamarinDyLean.Replay.wf sig Create_Generic_DAA_Key.deep bs73 (by decide +kernel) (by native_decide))

/-- Host_Load_Qk_For_Ceritfication in the honest transcript. -/
def bs74 : TamarinDyLean.Replay.Bindings :=
  [(⟨"PS", .pub⟩, .pub "$PS"),
   (⟨"AS", .pub⟩, .pub "$AS"),
   (⟨"keyID", .msg⟩, .fresh 203),
   (⟨"g", .msg⟩, .fresh 201),
   (⟨"aes_key", .msg⟩, .app "KDF_AES" [.fresh 9]),
   (⟨"genP", .msg⟩, .fresh 202),
   (⟨"TPM_EK_Seed", .fresh⟩, .fresh 10),
   (⟨"basename", .msg⟩, .pub "bottom"),
   (⟨"sl", .msg⟩, .fresh 185),
   (⟨"r", .msg⟩, .fresh 123),
   (⟨"y", .msg⟩, .fresh 1),
   (⟨"x", .msg⟩, .fresh 0),
   (⟨"Q", .msg⟩, .app "multp" [.fresh 38, .pub "P1"]),
   (⟨"E", .msg⟩, TamarinDyLean.Replay.ground bs72 ⟨"E", .msg⟩),
   (⟨"cv1", .msg⟩, .fresh 194)]
def i74 : transition.Input := ⟨.rule ⟨35, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs74, [205, 200])⟩
def s74 : ExecTrace := runStep transition s73 i74
theorem r74 : s74.Reachable transition := reachable_step r73 i74
  (TamarinDyLean.Replay.wf sig Host_Load_Qk_For_Ceritfication.deep bs74 (by decide +kernel) (by native_decide))

/-- ChanOut_S in the honest transcript. -/
def bs75 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$AS"),
   (⟨"B", .pub⟩, .pub "$PS"),
   (⟨"x", .msg⟩, .app "pair" [.app "pk" [.app "KDF_EK" [.fresh 10]], .app "pair" [.app "DAAKeyID" [.fresh 203], .app "pair" [.app "senc" [.fresh 201, .app "KDF_AES" [.fresh 9]], .app "pair" [.app "QPub" [.pub "Generic_DAA_public_data", .app "multp" [.fresh 201, .fresh 202]], .app "pair" [.app "H_k_6" [.pub "CredentialData", .app "multp" [.fresh 185, .app "multp" [.fresh 123, .pub "P1"]], TamarinDyLean.Replay.ground bs71 ⟨"S", .msg⟩, .app "multp" [.fresh 185, TamarinDyLean.Replay.ground bs54 ⟨"C", .msg⟩], .app "multp" [.fresh 185, TamarinDyLean.Replay.ground bs54 ⟨"D", .msg⟩], TamarinDyLean.Replay.ground bs72 ⟨"E", .msg⟩], .app "pair" [.app "Nonce" [.fresh 194], .pub "TPM2_Certify"]]]]]])]
def i75 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs75, [208, 17])⟩
def s75 : ExecTrace := runStep transition s74 i75
theorem r75 : s75.Reachable transition := reachable_step r74 i75
  (TamarinDyLean.Replay.wf sig ChanOut_S.deep bs75 (by decide +kernel) (by native_decide))

/-- ChanIn_S in the honest transcript. -/
def bs76 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$AS"),
   (⟨"B", .pub⟩, .pub "$PS"),
   (⟨"x", .msg⟩, TamarinDyLean.Replay.ground bs75 ⟨"x", .msg⟩)]
def i76 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs76, [211])⟩
def s76 : ExecTrace := runStep transition s75 i76
theorem r76 : s76.Reachable transition := reachable_step r75 i76
  (TamarinDyLean.Replay.wf sig ChanIn_S.deep bs76 (by decide +kernel) (by native_decide))

/-- TPM2_Load_And_Certify in the honest transcript. -/
def bs77 : TamarinDyLean.Replay.Bindings :=
  [(⟨"AS", .pub⟩, .pub "$AS"),
   (⟨"PS", .pub⟩, .pub "$PS"),
   (⟨"TPM_EK_Seed", .fresh⟩, .fresh 10),
   (⟨"keyID", .msg⟩, .fresh 203),
   (⟨"g", .fresh⟩, .fresh 201),
   (⟨"aes_key", .msg⟩, .app "KDF_AES" [.fresh 9]),
   (⟨"genP", .fresh⟩, .fresh 202),
   (⟨"R", .msg⟩, .app "multp" [.fresh 185, .app "multp" [.fresh 123, .pub "P1"]]),
   (⟨"S", .msg⟩, TamarinDyLean.Replay.ground bs71 ⟨"S", .msg⟩),
   (⟨"T", .msg⟩, .app "multp" [.fresh 185, TamarinDyLean.Replay.ground bs54 ⟨"C", .msg⟩]),
   (⟨"W", .msg⟩, .app "multp" [.fresh 185, TamarinDyLean.Replay.ground bs54 ⟨"D", .msg⟩]),
   (⟨"E", .msg⟩, TamarinDyLean.Replay.ground bs72 ⟨"E", .msg⟩),
   (⟨"cv1val_in", .msg⟩, .app "Nonce" [.fresh 194]),
   (⟨"f", .fresh⟩, .fresh 38),
   (⟨"cv1val", .msg⟩, .app "Nonce" [.fresh 194]),
   (⟨"r_cv1", .fresh⟩, .fresh 195),
   (⟨"rnd_n_C", .fresh⟩, .fresh 214)]
def i77 : transition.Input := ⟨.rule ⟨36, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs77, [213, 41, 12, 198])⟩
def s77 : ExecTrace := runStep transition s76 i77
theorem r77 : s77.Reachable transition := reachable_step r76 i77
  (TamarinDyLean.Replay.wf sig TPM2_Load_And_Certify.deep bs77 (by decide +kernel) (by native_decide))

/-- ChanOut_S in the honest transcript. -/
def bs78 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$PS"),
   (⟨"B", .pub⟩, .pub "$AS"),
   (⟨"x", .msg⟩, .app "pair" [.app "DAAKeyID" [.fresh 203], .app "pair" [.app "certData" [.pub "certificationData", .app "QName" [.pub "SHA256", .app "H_SHA256" [.app "QPub" [.pub "Generic_DAA_public_data", .app "multp" [.fresh 201, .fresh 202]]]]], .app "pair" [.app "plus" [.fresh 195, .app "multp" [.app "H_n_2" [.app "Nonce" [.fresh 214], .app "H_k_2" [.app "H_k_6" [.pub "CredentialData", TamarinDyLean.Replay.ground bs77 ⟨"R", .msg⟩, TamarinDyLean.Replay.ground bs71 ⟨"S", .msg⟩, TamarinDyLean.Replay.ground bs77 ⟨"T", .msg⟩, TamarinDyLean.Replay.ground bs77 ⟨"W", .msg⟩, TamarinDyLean.Replay.ground bs72 ⟨"E", .msg⟩], .app "H_6" [.app "certData" [.pub "certificationData", .app "QName" [.pub "SHA256", .app "H_SHA256" [.app "QPub" [.pub "Generic_DAA_public_data", .app "multp" [.fresh 201, .fresh 202]]]]]]]], .fresh 38]], .app "pair" [.app "Nonce" [.fresh 214], .pub "ret_TPM2_Certify"]]]])]
def i78 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs78, [216, 18])⟩
def s78 : ExecTrace := runStep transition s77 i78
theorem r78 : s78.Reachable transition := reachable_step r77 i78
  (TamarinDyLean.Replay.wf sig ChanOut_S.deep bs78 (by decide +kernel) (by native_decide))

/-- ChanIn_S in the honest transcript. -/
def bs79 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$PS"),
   (⟨"B", .pub⟩, .pub "$AS"),
   (⟨"x", .msg⟩, TamarinDyLean.Replay.ground bs78 ⟨"x", .msg⟩)]
def i79 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs79, [218])⟩
def s79 : ExecTrace := runStep transition s78 i79
theorem r79 : s79.Reachable transition := reachable_step r78 i79
  (TamarinDyLean.Replay.wf sig ChanIn_S.deep bs79 (by decide +kernel) (by native_decide))

/-- Host_Receive_Certified_Q_k in the honest transcript. -/
def bs80 : TamarinDyLean.Replay.Bindings :=
  [(⟨"PS", .pub⟩, .pub "$PS"),
   (⟨"AS", .pub⟩, .pub "$AS"),
   (⟨"keyID", .msg⟩, .fresh 203),
   (⟨"g", .msg⟩, .fresh 201),
   (⟨"genP", .msg⟩, .fresh 202),
   (⟨"r_cv1", .msg⟩, .fresh 195),
   (⟨"h2", .msg⟩, .app "H_n_2" [.app "Nonce" [.fresh 214], .app "H_k_2" [.app "H_k_6" [.pub "CredentialData", TamarinDyLean.Replay.ground bs77 ⟨"R", .msg⟩, TamarinDyLean.Replay.ground bs71 ⟨"S", .msg⟩, TamarinDyLean.Replay.ground bs77 ⟨"T", .msg⟩, TamarinDyLean.Replay.ground bs77 ⟨"W", .msg⟩, TamarinDyLean.Replay.ground bs72 ⟨"E", .msg⟩], .app "H_6" [.app "certData" [.pub "certificationData", .app "QName" [.pub "SHA256", .app "H_SHA256" [.app "QPub" [.pub "Generic_DAA_public_data", .app "multp" [.fresh 201, .fresh 202]]]]]]]]),
   (⟨"f", .msg⟩, .fresh 38),
   (⟨"rnd_n_C", .msg⟩, .fresh 214),
   (⟨"TPM_EK_Seed", .fresh⟩, .fresh 10),
   (⟨"small_c", .msg⟩, .app "H_k_6" [.pub "CredentialData", TamarinDyLean.Replay.ground bs77 ⟨"R", .msg⟩, TamarinDyLean.Replay.ground bs71 ⟨"S", .msg⟩, TamarinDyLean.Replay.ground bs77 ⟨"T", .msg⟩, TamarinDyLean.Replay.ground bs77 ⟨"W", .msg⟩, TamarinDyLean.Replay.ground bs72 ⟨"E", .msg⟩]),
   (⟨"sl", .msg⟩, .fresh 185),
   (⟨"A", .msg⟩, .app "multp" [.fresh 123, .pub "P1"]),
   (⟨"B", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"B", .msg⟩),
   (⟨"C", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"C", .msg⟩),
   (⟨"D", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"D", .msg⟩),
   (⟨"S", .msg⟩, TamarinDyLean.Replay.ground bs71 ⟨"S", .msg⟩)]
def i80 : transition.Input := ⟨.rule ⟨37, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs80, [220, 209])⟩
def s80 : ExecTrace := runStep transition s79 i80
theorem r80 : s80.Reachable transition := reachable_step r79 i80
  (TamarinDyLean.Replay.wf sig Host_Receive_Certified_Q_k.deep bs80 (by decide +kernel) (by native_decide))

theorem oracle_correctness_two_certs_different_credentials_proof : oracle_correctness_two_certs_different_credentials := by
  apply (semantics_iff oracle_correctness_two_certs_different_credentials.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
  exact ⟨s80, r80, linear_of_nodup s80 (by native_decide),
    TamarinDyLean.Replay.restrictions _ _ (by native_decide),
    TamarinDyLean.ev_true (actionAt_iff s80) (by native_decide)⟩

end TPM_DAA_JoinCertify_with_fix_noBSN.Replay.DifferentCredentials
