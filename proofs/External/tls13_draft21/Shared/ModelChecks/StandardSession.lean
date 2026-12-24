import External.tls13_draft21.Shared.ModelChecks.SampleEquations

set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
namespace TLS13Draft21.StandardSession
open Tamarin.Semantics Marks Credentials Ordinary Itinerary Observations

def v0 : Value := make "pair" [publicName "43",publicName "0x0304"] rfl
def v1 : Value := make "pair" [publicName "group1",publicName "group2"] rfl
def v2 : Value := make "pair" [publicName "10",v1] rfl
def v3 : Value := make "pair" [publicName "13",publicName "0"] rfl
def v4 : Value := make "exp" [publicName "group1",nonce 3] rfl
def v5 : Value := make "pair" [publicName "group1",v4] rfl
def v6 : Value := make "pair" [publicName "40",v5] rfl
def v7 : Value := make "pair" [v3,v6] rfl
def v8 : Value := make "pair" [v2,v7] rfl
def v9 : Value := make "pair" [v0,v8] rfl
def v10 : Value := make "pair" [publicName "0",v9] rfl
def v11 : Value := make "pair" [publicName "0",v10] rfl
def v12 : Value := make "pair" [publicName "0",v11] rfl
def v13 : Value := make "pair" [nonce 2,v12] rfl
def v14 : Value := make "pair" [publicName "0x0303",v13] rfl
def v15 : Value := make "pair" [publicName "1",v14] rfl
def v16 : Value := make "pair" [publicName "0",publicName "0"] rfl
def v17 : Value := make "pair" [publicName "0",v15] rfl
def v18 : Value := make "exp" [publicName "group1",nonce 6] rfl
def v19 : Value := make "pair" [publicName "group1",v18] rfl
def v20 : Value := make "pair" [publicName "40",v19] rfl
def v21 : Value := make "pair" [v3,v20] rfl
def v22 : Value := make "pair" [publicName "0",v21] rfl
def v23 : Value := make "pair" [nonce 5,v22] rfl
def v24 : Value := make "pair" [publicName "0x0303",v23] rfl
def v25 : Value := make "pair" [publicName "2",v24] rfl
def v26 : Value := make "Extract" [publicName "0",publicName "0"] rfl
def v27 : Value := make "pair" [v17,v25] rfl
def v28 : Value := make "exp" [v4,nonce 6] rfl
def v29 : Value := make "Extract" [v28,v26] rfl
def v30 : Value := make "Extract" [publicName "0",v29] rfl
def v31 : Value := make "h" [v27] rfl
def v32 : Value := make "pair" [publicName "clienthts",v31] rfl
def v33 : Value := make "Expand" [v29,v32,publicName "32"] rfl
def v34 : Value := make "pair" [publicName "kshe_wk",publicName "0"] rfl
def v35 : Value := make "Expand" [v33,v34,publicName "32"] rfl
def v36 : Value := make "pair" [publicName "serverhts",v31] rfl
def v37 : Value := make "Expand" [v29,v36,publicName "32"] rfl
def v38 : Value := make "Expand" [v37,v34,publicName "32"] rfl
def v39 : Value := make "pair" [publicName "8",publicName "0"] rfl
def v40 : Value := make "senc" [v39,v38] rfl
def v41 : Value := make "pair" [v27,v39] rfl
def v42 : Value := make "pk" [nonce 0] rfl
def v43 : Value := make "pair" [publicName "0",v42] rfl
def v44 : Value := make "pair" [publicName "11",v43] rfl
def v45 : Value := make "pair" [v41,v44] rfl
def v46 : Value := make "h" [v45] rfl
def v47 : Value := make "pair" [publicName "server_cv",v46] rfl
def v48 : Value := make "sign" [v47,nonce 0] rfl
def v49 : Value := make "pair" [publicName "15",v48] rfl
def v50 : Value := make "pair" [v45,v49] rfl
def v51 : Value := make "h" [v50] rfl
def v52 : Value := make "pair" [publicName "serverhts",v51] rfl
def v53 : Value := make "Expand" [v29,v52,publicName "32"] rfl
def v54 : Value := make "pair" [publicName "fin",publicName "0"] rfl
def v55 : Value := make "Expand" [v53,v54,publicName "32"] rfl
def v56 : Value := make "pair" [v55,v51] rfl
def v57 : Value := make "hmac" [v56] rfl
def v58 : Value := make "pair" [publicName "20",v57] rfl
def v59 : Value := make "pair" [v49,v58] rfl
def v60 : Value := make "pair" [v44,v59] rfl
def v61 : Value := make "senc" [v60,v38] rfl
def v62 : Value := make "pair" [v50,v58] rfl
def v63 : Value := make "h" [v62] rfl
def v64 : Value := make "pair" [publicName "clientats",v63] rfl
def v65 : Value := make "Expand" [v30,v64,publicName "32"] rfl
def v66 : Value := make "pair" [publicName "serverats",v63] rfl
def v67 : Value := make "Expand" [v30,v66,publicName "32"] rfl
def v68 : Value := make "pair" [publicName "0",publicName "auth"] rfl
def v69 : Value := make "pair" [publicName "ems",v63] rfl
def v70 : Value := make "Expand" [v30,v69,publicName "32"] rfl
def v71 : Value := make "pair" [publicName "clienthts",v63] rfl
def v72 : Value := make "Expand" [v29,v71,publicName "32"] rfl
def v73 : Value := make "Expand" [v72,v54,publicName "32"] rfl
def v74 : Value := make "pair" [v73,v63] rfl
def v75 : Value := make "hmac" [v74] rfl
def v76 : Value := make "pair" [publicName "20",v75] rfl
def v77 : Value := make "senc" [v76,v35] rfl
def v78 : Value := make "pair" [publicName "auth",publicName "0"] rfl
def v79 : Value := make "verify" [v48,v47,v42] rfl
def v80 : Value := make "true" [] rfl
def v81 : Value := make "exp" [v18,nonce 3] rfl
def v82 : Value := make "pair" [publicName "adke_wk",publicName "0"] rfl
def v83 : Value := make "Expand" [v65,v82,publicName "32"] rfl
def v84 : Value := make "Expand" [v67,v82,publicName "32"] rfl
def v85 : Value := make "pair" [v83,v84] rfl
def v86 : Value := make "pair" [v84,v83] rfl
def v87 : Value := make "pair" [nonce 2,nonce 5] rfl

def freshFrame (n : Nat) : Frame := ⟨freshRule,⟨[],[("x",n)],[]⟩,[]⟩

def plan : Plan := [
  freshFrame 0,
  freshFrame 1,
  freshFrame 2,
  freshFrame 3,
  freshFrame 4,
  freshFrame 5,
  freshFrame 6,
  -- Register_pk
  ⟨B.rules[0],
    ⟨[("A","bob")],
    [],
    []⟩, [6]⟩,
  -- Register_pk
  ⟨B.rules[0],
    ⟨[("A","alice")],
    [("ltkA",1)],
    []⟩, [8]⟩,
  -- client_hello
  ⟨B.rules[2],
    ⟨[("C","alice"),("S","bob"),("g1","group1"),("g2","group2")],
    [("nc",2),("x",3)],
    []⟩, [10, 9]⟩,
  -- start_server
  ⟨B.rules[12],
    ⟨[("C","alice"),("S","bob"),("g","group1")],
    [("tid",4)],
    []⟩, [11]⟩,
  -- Out
  ⟨outRule,
    ⟨[],
    [],
    [("x",v15)]⟩, [3]⟩,
  -- In
  ⟨inRule,
    ⟨[],
    [],
    [("x",v15)]⟩, [0]⟩,
  -- recv_client_hello
  ⟨B.rules[13],
    ⟨[("g1","group1"),("g2","group2"),("new_g","group1"),("S","bob"),
     ("C","alice")],
    [("new_ns",5),("tid",4)],
    [("new_nc",nonce 2),("new_x",nonce 3),("p_sg",publicName "group1"),("p_psk_ke_mode",publicName "na"),
     ("p_auth_status",v16)]⟩, [0, 11, 1]⟩,
  -- server_hello
  ⟨B.rules[15],
    ⟨[("S","bob"),("C","alice"),("p_g","group1")],
    [("tid",4),("y",6)],
    [("p_messages",v17),("p_nc",nonce 2),("p_ns",nonce 5),("p_sg",publicName "group1"),
     ("some_x",nonce 3),("p_psk_ke_mode",publicName "na"),("p_auth_status",v16)]⟩, [0, 9]⟩,
  -- Out
  ⟨outRule,
    ⟨[],
    [],
    [("x",v25)]⟩, [2]⟩,
  -- In
  ⟨inRule,
    ⟨[],
    [],
    [("x",v25)]⟩, [0]⟩,
  -- recv_server_hello
  ⟨B.rules[4],
    ⟨[("C","alice"),("S","bob"),("g","group1")],
    [("tid",2),("x",3)],
    [("p_messages",v17),("p_nc",nonce 2),("p_sg",v1),("p_gx",v4),
     ("p_psk_ke_mode",publicName "na"),("p_es",v26),("p_auth_status",v16),("new_ns",nonce 5),
     ("new_y",nonce 6)]⟩, [5, 0]⟩,
  -- server_gen_keys
  ⟨B.rules[16],
    ⟨[("S","bob"),("C","alice")],
    [("tid",4)],
    [("p_messages",v27),("p_nc",nonce 2),("p_ns",nonce 5),("p_g",publicName "group1"),
     ("p_sg",publicName "group1"),("p_y",nonce 6),("p_gx",v4),("p_gy",v18),
     ("p_gxy",v28),("p_psk_ke_mode",publicName "na"),("p_es",v26),("p_auth_status",v16)]⟩, [2, 2]⟩,
  -- client_gen_keys
  ⟨B.rules[5],
    ⟨[("C","alice"),("S","bob")],
    [("tid",2)],
    [("p_messages",v27),("p_nc",nonce 2),("p_ns",nonce 5),("p_g",publicName "group1"),
     ("p_sg",v1),("p_x",nonce 3),("p_gx",v4),("p_gy",v18),
     ("p_gxy",v28),("p_psk_ke_mode",publicName "na"),("p_es",v26),("p_auth_status",v16)]⟩, [1, 3]⟩,
  -- encrypted_extensions
  ⟨B.rules[17],
    ⟨[("S","bob"),("C","alice")],
    [("tid",4)],
    [("p_messages",v27),("p_nc",nonce 2),("p_ns",nonce 5),("p_g",publicName "group1"),
     ("p_sg",publicName "group1"),("p_y",nonce 6),("p_gx",v4),("p_gy",v18),
     ("p_gxy",v28),("p_psk_ke_mode",publicName "na"),("p_es",v26),("p_hs",v29),
     ("p_ms",v30),("p_hs_keyc",v35),("p_hs_keys",v38),("p_auth_status",v16)]⟩, [1]⟩,
  -- Out
  ⟨outRule,
    ⟨[],
    [],
    [("x",v40)]⟩, [1]⟩,
  -- In
  ⟨inRule,
    ⟨[],
    [],
    [("x",v40)]⟩, [0]⟩,
  -- recv_encrypted_extensions
  ⟨B.rules[6],
    ⟨[("C","alice"),("S","bob")],
    [("tid",2)],
    [("p_messages",v27),("p_nc",nonce 2),("p_ns",nonce 5),("p_g",publicName "group1"),
     ("p_sg",v1),("p_x",nonce 3),("p_gx",v4),("p_gy",v18),
     ("p_gxy",v28),("p_psk_ke_mode",publicName "na"),("p_es",v26),("p_hs",v29),
     ("p_ms",v30),("p_hs_keyc",v35),("p_hs_keys",v38),("p_auth_status",v16)]⟩, [3, 0]⟩,
  -- skip_certificate_request
  ⟨B.rules[19],
    ⟨[("S","bob"),("C","alice")],
    [("tid",4)],
    [("p_messages",v41),("p_nc",nonce 2),("p_ns",nonce 5),("p_g",publicName "group1"),
     ("p_sg",publicName "group1"),("p_y",nonce 6),("p_gx",v4),("p_gy",v18),
     ("p_gxy",v28),("p_psk_ke_mode",publicName "na"),("p_es",v26),("p_hs",v29),
     ("p_ms",v30),("p_hs_keyc",v35),("p_hs_keys",v38),("p_auth_status",v16)]⟩, [2]⟩,
  -- skip_recv_certificate_request
  ⟨B.rules[8],
    ⟨[("C","alice"),("S","bob")],
    [("tid",2)],
    [("p_messages",v41),("p_nc",nonce 2),("p_ns",nonce 5),("p_g",publicName "group1"),
     ("p_sg",v1),("p_x",nonce 3),("p_gx",v4),("p_gy",v18),
     ("p_gxy",v28),("p_psk_ke_mode",publicName "na"),("p_es",v26),("p_hs",v29),
     ("p_ms",v30),("p_hs_keyc",v35),("p_hs_keys",v38),("p_auth_status",v16)]⟩, [1]⟩,
  -- server_auth
  ⟨B.rules[20],
    ⟨[("S","bob"),("C","alice")],
    [("tid",4)],
    [("p_messages",v41),("p_nc",nonce 2),("p_ns",nonce 5),("p_g",publicName "group1"),
     ("p_sg",publicName "group1"),("p_y",nonce 6),("p_gx",v4),("p_gy",v18),
     ("p_gxy",v28),("p_psk_ke_mode",publicName "na"),("p_es",v26),("p_hs",v29),
     ("p_ms",v30),("p_hs_keyc",v35),("p_hs_keys",v38),("p_auth_status",v16)]⟩, [1, 7]⟩,
  -- Out
  ⟨outRule,
    ⟨[],
    [],
    [("x",v61)]⟩, [2]⟩,
  -- In
  ⟨inRule,
    ⟨[],
    [],
    [("x",v61)]⟩, [0]⟩,
  -- recv_server_auth
  ⟨B.rules[9],
    ⟨[("C","alice"),("S","bob")],
    [("tid",2)],
    [("p_messages",v41),("p_nc",nonce 2),("p_ns",nonce 5),("p_g",publicName "group1"),
     ("p_sg",v1),("p_x",nonce 3),("p_gx",v4),("p_gy",v18),
     ("p_gxy",v28),("p_es",v26),("p_hs",v29),("p_ms",v30),
     ("p_hs_keyc",v35),("p_hs_keys",v38),("p_auth_status",v16),("signature",v48),
     ("verify_data",v57)]⟩, [5, 11, 0]⟩,
  -- client_auth
  ⟨B.rules[10],
    ⟨[("C","alice"),("S","bob")],
    [("tid",2)],
    [("p_messages",v62),("p_nc",nonce 2),("p_ns",nonce 5),("p_g",publicName "group1"),
     ("p_sg",v1),("p_x",nonce 3),("p_gx",v4),("p_gy",v18),
     ("p_gxy",v28),("p_psk_ke_mode",publicName "na"),("p_es",v26),("p_hs",v29),
     ("p_ms",v30),("p_cats",v65),("p_sats",v67),("p_hs_keyc",v35),
     ("p_hs_keys",v38),("p_auth_status",v68),("p_ems",v70)]⟩, [0]⟩,
  -- Out
  ⟨outRule,
    ⟨[],
    [],
    [("x",v77)]⟩, [1]⟩,
  -- In
  ⟨inRule,
    ⟨[],
    [],
    [("x",v77)]⟩, [0]⟩,
  -- recv_client_auth
  ⟨B.rules[21],
    ⟨[("S","bob"),("C","alice")],
    [("tid",4)],
    [("p_messages",v62),("p_nc",nonce 2),("p_ns",nonce 5),("p_g",publicName "group1"),
     ("p_sg",publicName "group1"),("p_y",nonce 6),("p_gx",v4),("p_gy",v18),
     ("p_gxy",v28),("p_psk_ke_mode",publicName "na"),("p_es",v26),("p_hs",v29),
     ("p_ms",v30),("p_cats",v65),("p_sats",v67),("p_hs_keyc",v35),
     ("p_hs_keys",v38),("p_auth_status",v78),("p_ems",v70),("verify_data",v75)]⟩, [7, 0]⟩]

theorem enabled : ready [] plan := by
  refine ⟨trivial,?_⟩
  refine ⟨trivial,?_⟩
  refine ⟨trivial,?_⟩
  refine ⟨trivial,?_⟩
  refine ⟨trivial,?_⟩
  refine ⟨trivial,?_⟩
  refine ⟨trivial,?_⟩
  refine ⟨⟨rfl,trivial⟩,?_⟩
  refine ⟨⟨rfl,trivial⟩,?_⟩
  refine ⟨⟨rfl,rfl,trivial⟩,?_⟩
  refine ⟨⟨rfl,trivial⟩,?_⟩
  refine ⟨⟨rfl,trivial⟩,?_⟩
  refine ⟨⟨rfl,trivial⟩,?_⟩
  refine ⟨⟨rfl,rfl,rfl,trivial⟩,?_⟩
  refine ⟨⟨rfl,rfl,trivial⟩,?_⟩
  refine ⟨⟨rfl,trivial⟩,?_⟩
  refine ⟨⟨rfl,trivial⟩,?_⟩
  refine ⟨⟨rfl,rfl,trivial⟩,?_⟩
  refine ⟨⟨rfl,rfl,trivial⟩,?_⟩
  refine ⟨⟨congrArg (fun z => some (row "F_State_C2a"
        [cls (.fresh 2),lit "alice",lit "bob",lit "0",cls v27.val,cls (.fresh 2),cls (.fresh 5),lit "group1",cls v1.val,lit "0",cls (.fresh 3),lit "0",cls v4.val,cls v18.val,
         z,lit "na",lit "0",lit "0",cls v26.val,lit "0",lit "0",lit "0",lit "0",lit "0",lit "0",cls v16.val,lit "0",lit "0",lit "0"]))
      (SampleEquations.exchange SampleEquations.g (.fresh 6) (.fresh 3)),rfl,trivial⟩,?_⟩
  refine ⟨⟨rfl,trivial⟩,?_⟩
  refine ⟨⟨rfl,trivial⟩,?_⟩
  refine ⟨⟨rfl,trivial⟩,?_⟩
  refine ⟨⟨rfl,rfl,trivial⟩,?_⟩
  refine ⟨⟨rfl,trivial⟩,?_⟩
  refine ⟨⟨rfl,trivial⟩,?_⟩
  refine ⟨⟨rfl,rfl,trivial⟩,?_⟩
  refine ⟨⟨rfl,trivial⟩,?_⟩
  refine ⟨⟨rfl,trivial⟩,?_⟩
  refine ⟨⟨rfl,rfl,rfl,trivial⟩,?_⟩
  refine ⟨⟨rfl,trivial⟩,?_⟩
  refine ⟨⟨rfl,trivial⟩,?_⟩
  refine ⟨⟨rfl,trivial⟩,?_⟩
  refine ⟨⟨rfl,rfl,trivial⟩,?_⟩
  exact trivial

theorem membership : included B plan := by
  refine ⟨List.mem_append_right _ (.head _),?_⟩
  refine ⟨List.mem_append_right _ (.head _),?_⟩
  refine ⟨List.mem_append_right _ (.head _),?_⟩
  refine ⟨List.mem_append_right _ (.head _),?_⟩
  refine ⟨List.mem_append_right _ (.head _),?_⟩
  refine ⟨List.mem_append_right _ (.head _),?_⟩
  refine ⟨List.mem_append_right _ (.head _),?_⟩
  refine ⟨List.getElem_mem (n := 0) (by decide),?_⟩
  refine ⟨List.getElem_mem (n := 0) (by decide),?_⟩
  refine ⟨List.getElem_mem (n := 2) (by decide),?_⟩
  refine ⟨List.getElem_mem (n := 12) (by decide),?_⟩
  refine ⟨List.getElem_mem (n := 53) (by decide),?_⟩
  refine ⟨List.getElem_mem (n := 54) (by decide),?_⟩
  refine ⟨List.getElem_mem (n := 13) (by decide),?_⟩
  refine ⟨List.getElem_mem (n := 15) (by decide),?_⟩
  refine ⟨List.getElem_mem (n := 53) (by decide),?_⟩
  refine ⟨List.getElem_mem (n := 54) (by decide),?_⟩
  refine ⟨List.getElem_mem (n := 4) (by decide),?_⟩
  refine ⟨List.getElem_mem (n := 16) (by decide),?_⟩
  refine ⟨List.getElem_mem (n := 5) (by decide),?_⟩
  refine ⟨List.getElem_mem (n := 17) (by decide),?_⟩
  refine ⟨List.getElem_mem (n := 53) (by decide),?_⟩
  refine ⟨List.getElem_mem (n := 54) (by decide),?_⟩
  refine ⟨List.getElem_mem (n := 6) (by decide),?_⟩
  refine ⟨List.getElem_mem (n := 19) (by decide),?_⟩
  refine ⟨List.getElem_mem (n := 8) (by decide),?_⟩
  refine ⟨List.getElem_mem (n := 20) (by decide),?_⟩
  refine ⟨List.getElem_mem (n := 53) (by decide),?_⟩
  refine ⟨List.getElem_mem (n := 54) (by decide),?_⟩
  refine ⟨List.getElem_mem (n := 9) (by decide),?_⟩
  refine ⟨List.getElem_mem (n := 10) (by decide),?_⟩
  refine ⟨List.getElem_mem (n := 53) (by decide),?_⟩
  refine ⟨List.getElem_mem (n := 54) (by decide),?_⟩
  refine ⟨List.getElem_mem (n := 21) (by decide),?_⟩
  exact trivial

theorem numbering : numbered 0 plan := by
  refine ⟨.inr rfl,?_⟩
  refine ⟨.inr rfl,?_⟩
  refine ⟨.inr rfl,?_⟩
  refine ⟨.inr rfl,?_⟩
  refine ⟨.inr rfl,?_⟩
  refine ⟨.inr rfl,?_⟩
  refine ⟨.inr rfl,?_⟩
  refine ⟨.inl (by decide +kernel),?_⟩
  refine ⟨.inl (by decide +kernel),?_⟩
  refine ⟨.inl (by decide +kernel),?_⟩
  refine ⟨.inl (by decide +kernel),?_⟩
  refine ⟨.inl (by decide +kernel),?_⟩
  refine ⟨.inl (by decide +kernel),?_⟩
  refine ⟨.inl (by decide +kernel),?_⟩
  refine ⟨.inl (by decide +kernel),?_⟩
  refine ⟨.inl (by decide +kernel),?_⟩
  refine ⟨.inl (by decide +kernel),?_⟩
  refine ⟨.inl (by decide +kernel),?_⟩
  refine ⟨.inl (by decide +kernel),?_⟩
  refine ⟨.inl (by decide +kernel),?_⟩
  refine ⟨.inl (by decide +kernel),?_⟩
  refine ⟨.inl (by decide +kernel),?_⟩
  refine ⟨.inl (by decide +kernel),?_⟩
  refine ⟨.inl (by decide +kernel),?_⟩
  refine ⟨.inl (by decide +kernel),?_⟩
  refine ⟨.inl (by decide +kernel),?_⟩
  refine ⟨.inl (by decide +kernel),?_⟩
  refine ⟨.inl (by decide +kernel),?_⟩
  refine ⟨.inl (by decide +kernel),?_⟩
  refine ⟨.inl (by decide +kernel),?_⟩
  refine ⟨.inl (by decide +kernel),?_⟩
  refine ⟨.inl (by decide +kernel),?_⟩
  refine ⟨.inl (by decide +kernel),?_⟩
  refine ⟨.inl (by decide +kernel),?_⟩
  exact trivial

theorem isTrace : IsTrace sig (theory B).protocolAndDeductionRules (Itinerary.trace plan) :=
  legal membership enabled numbering

#tamarin_check_axioms isTrace

theorem rowsEq : table plan "Eq" =
    [(tick 14,[lit "group1",lit "group1"]),
      (tick 26,[lit "na",lit "na"]),
      (tick 29,[lit "na",lit "na"]),
      (tick 29,[cls v79.val,cls v80.val]),
      (tick 29,[cls v57.val,cls v57.val]),
      (tick 33,[cls v75.val,cls v75.val])] := rfl

theorem rowsNeq : table plan "Neq" =
    [(tick 9,[lit "group1",lit "group2"]),
      (tick 13,[lit "group1",lit "group2"]),
      (tick 14,[cls v4.val,lit "group1"]),
      (tick 14,[cls v28.val,lit "group1"]),
      (tick 17,[cls v18.val,lit "group1"]),
      (tick 17,[cls v81.val,lit "group1"])] := rfl

theorem rowsGenLtk : table plan "GenLtk" =
    [(tick 7,[lit "bob",cls (.fresh 0)]),
      (tick 8,[lit "alice",cls (.fresh 1)])] := rfl

theorem rowsStart : table plan "Start" =
    [(tick 9,[cls (.fresh 2),lit "alice",lit "client"]),
      (tick 10,[cls (.fresh 4),lit "bob",lit "server"])] := rfl

theorem rowsSessionKey : table plan "SessionKey" =
    [(tick 30,[cls (.fresh 2),lit "alice",lit "bob",cls v68.val,cls v85.val]),
      (tick 33,[cls (.fresh 4),lit "bob",lit "alice",cls v78.val,cls v86.val])] := rfl

theorem rowsRNonces : table plan "RNonces" =
    [(tick 14,[cls (.fresh 4),lit "bob",lit "server",cls v87.val]),
      (tick 17,[cls (.fresh 2),lit "alice",lit "client",cls v87.val])] := rfl

theorem rowsRevLtk : table plan "RevLtk" =
    [] := rfl

theorem rowsRevDHExp : table plan "RevDHExp" =
    [] := rfl

theorem rowsRevealPSK : table plan "RevealPSK" =
    [] := rfl

end TLS13Draft21.StandardSession
