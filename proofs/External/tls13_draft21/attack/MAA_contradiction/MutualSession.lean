import External.tls13_draft21.Shared.ModelChecks.SampleEquations
import External.tls13_draft21.attack.MAA_contradiction.Theory

set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
namespace TLS13Draft21.MutualSession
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
def v42 : Value := make "pair" [publicName "13",v16] rfl
def v43 : Value := make "senc" [v42,v38] rfl
def v44 : Value := make "pair" [v41,v42] rfl
def v45 : Value := make "pk" [nonce 0] rfl
def v46 : Value := make "pair" [publicName "0",v45] rfl
def v47 : Value := make "pair" [publicName "11",v46] rfl
def v48 : Value := make "pair" [v44,v47] rfl
def v49 : Value := make "h" [v48] rfl
def v50 : Value := make "pair" [publicName "server_cv",v49] rfl
def v51 : Value := make "sign" [v50,nonce 0] rfl
def v52 : Value := make "pair" [publicName "15",v51] rfl
def v53 : Value := make "pair" [v48,v52] rfl
def v54 : Value := make "h" [v53] rfl
def v55 : Value := make "pair" [publicName "serverhts",v54] rfl
def v56 : Value := make "Expand" [v29,v55,publicName "32"] rfl
def v57 : Value := make "pair" [publicName "fin",publicName "0"] rfl
def v58 : Value := make "Expand" [v56,v57,publicName "32"] rfl
def v59 : Value := make "pair" [v58,v54] rfl
def v60 : Value := make "hmac" [v59] rfl
def v61 : Value := make "pair" [publicName "20",v60] rfl
def v62 : Value := make "pair" [v52,v61] rfl
def v63 : Value := make "pair" [v47,v62] rfl
def v64 : Value := make "senc" [v63,v38] rfl
def v65 : Value := make "pair" [v53,v61] rfl
def v66 : Value := make "h" [v65] rfl
def v67 : Value := make "pair" [publicName "clientats",v66] rfl
def v68 : Value := make "Expand" [v30,v67,publicName "32"] rfl
def v69 : Value := make "pair" [publicName "serverats",v66] rfl
def v70 : Value := make "Expand" [v30,v69,publicName "32"] rfl
def v71 : Value := make "pair" [publicName "0",publicName "auth"] rfl
def v72 : Value := make "pair" [publicName "ems",v66] rfl
def v73 : Value := make "Expand" [v30,v72,publicName "32"] rfl
def v74 : Value := make "pk" [nonce 1] rfl
def v75 : Value := make "pair" [publicName "0",v74] rfl
def v76 : Value := make "pair" [publicName "11",v75] rfl
def v77 : Value := make "pair" [v65,v76] rfl
def v78 : Value := make "h" [v77] rfl
def v79 : Value := make "pair" [publicName "client_cv",v78] rfl
def v80 : Value := make "sign" [v79,nonce 1] rfl
def v81 : Value := make "pair" [publicName "15",v80] rfl
def v82 : Value := make "pair" [v77,v81] rfl
def v83 : Value := make "h" [v82] rfl
def v84 : Value := make "pair" [publicName "clienthts",v83] rfl
def v85 : Value := make "Expand" [v29,v84,publicName "32"] rfl
def v86 : Value := make "Expand" [v85,v57,publicName "32"] rfl
def v87 : Value := make "pair" [v86,v83] rfl
def v88 : Value := make "hmac" [v87] rfl
def v89 : Value := make "pair" [publicName "20",v88] rfl
def v90 : Value := make "pair" [v81,v89] rfl
def v91 : Value := make "pair" [v76,v90] rfl
def v92 : Value := make "senc" [v91,v35] rfl
def v93 : Value := make "pair" [publicName "auth",publicName "0"] rfl
def v94 : Value := make "pair" [publicName "auth",publicName "auth"] rfl
def v95 : Value := make "pair" [publicName "adke_wk",publicName "0"] rfl
def v96 : Value := make "Expand" [v68,v95,publicName "32"] rfl
def v97 : Value := make "pair" [nonce 7,publicName "23"] rfl
def v98 : Value := make "senc" [v97,v96] rfl
def v99 : Value := make "Expand" [v70,v95,publicName "32"] rfl
def v100 : Value := make "pair" [nonce 8,publicName "23"] rfl
def v101 : Value := make "senc" [v100,v99] rfl
def v102 : Value := make "verify" [v51,v50,v45] rfl
def v103 : Value := make "true" [] rfl
def v104 : Value := make "verify" [v80,v79,v74] rfl
def v105 : Value := make "exp" [v18,nonce 3] rfl
def v106 : Value := make "pair" [publicName "bob",v71] rfl
def v107 : Value := make "pair" [publicName "alice",v94] rfl

def freshFrame (n : Nat) : Frame := ⟨freshRule,⟨[],[("x",n)],[]⟩,[]⟩

def plan : Plan := [
  freshFrame 0,
  freshFrame 1,
  freshFrame 2,
  freshFrame 3,
  freshFrame 4,
  freshFrame 5,
  freshFrame 6,
  freshFrame 7,
  freshFrame 8,
  -- Register_pk
  ⟨Mutual_Authentication_Agreement.deep.rules[0],
    ⟨[("A","bob")],
    [],
    []⟩, [8]⟩,
  -- Register_pk
  ⟨Mutual_Authentication_Agreement.deep.rules[0],
    ⟨[("A","alice")],
    [("ltkA",1)],
    []⟩, [10]⟩,
  -- client_hello
  ⟨Mutual_Authentication_Agreement.deep.rules[2],
    ⟨[("C","alice"),("S","bob"),("g1","group1"),("g2","group2")],
    [("nc",2),("x",3)],
    []⟩, [12, 11]⟩,
  -- start_server
  ⟨Mutual_Authentication_Agreement.deep.rules[12],
    ⟨[("C","alice"),("S","bob"),("g","group1")],
    [("tid",4)],
    []⟩, [12]⟩,
  -- in_out
  ⟨Mutual_Authentication_Agreement.deep.rules[35],
    ⟨[],
    [],
    [("m",v15)]⟩, [2]⟩,
  -- recv_client_hello
  ⟨Mutual_Authentication_Agreement.deep.rules[13],
    ⟨[("g1","group1"),("g2","group2"),("new_g","group1"),("S","bob"),
     ("C","alice")],
    [("new_ns",5)],
    [("new_nc",nonce 2),("new_x",nonce 3),("tid",nonce 4),("prev_sg",publicName "group1"),
     ("prev_psk_ke_mode",publicName "na"),("prev_auth_status",v16)]⟩, [0, 11, 0]⟩,
  -- server_hello
  ⟨Mutual_Authentication_Agreement.deep.rules[15],
    ⟨[("S","bob"),("C","alice"),("prev_g","group1")],
    [("y",6)],
    [("tid",nonce 4),("prev_messages",v17),("prev_nc",nonce 2),("prev_ns",nonce 5),
     ("prev_sg",publicName "group1"),("some_x",nonce 3),("prev_psk_ke_mode",publicName "na"),("prev_auth_status",v16)]⟩, [0, 9]⟩,
  -- in_out
  ⟨Mutual_Authentication_Agreement.deep.rules[35],
    ⟨[],
    [],
    [("m",v25)]⟩, [1]⟩,
  -- recv_server_hello
  ⟨Mutual_Authentication_Agreement.deep.rules[4],
    ⟨[("C","alice"),("S","bob"),("g","group1")],
    [("x",3)],
    [("tid",nonce 2),("prev_messages",v17),("prev_nc",nonce 2),("prev_sg",v1),
     ("prev_gx",v4),("prev_psk_ke_mode",publicName "na"),("prev_es",v26),("prev_auth_status",v16),
     ("new_ns",nonce 5),("new_y",nonce 6)]⟩, [2, 0]⟩,
  -- server_gen_keys
  ⟨Mutual_Authentication_Agreement.deep.rules[16],
    ⟨[("S","bob"),("C","alice")],
    [],
    [("tid",nonce 4),("prev_messages",v27),("prev_nc",nonce 2),("prev_ns",nonce 5),
     ("prev_g",publicName "group1"),("prev_sg",publicName "group1"),("prev_y",nonce 6),("prev_gx",v4),
     ("prev_gy",v18),("prev_gxy",v28),("prev_psk_ke_mode",publicName "na"),("prev_es",v26),
     ("prev_auth_status",v16)]⟩, [1]⟩,
  -- client_gen_keys
  ⟨Mutual_Authentication_Agreement.deep.rules[5],
    ⟨[("C","alice"),("S","bob")],
    [],
    [("tid",nonce 2),("prev_messages",v27),("prev_nc",nonce 2),("prev_ns",nonce 5),
     ("prev_g",publicName "group1"),("prev_sg",v1),("prev_x",nonce 3),("prev_gx",v4),
     ("prev_gy",v18),("prev_gxy",v28),("prev_psk_ke_mode",publicName "na"),("prev_es",v26),
     ("prev_auth_status",v16)]⟩, [1]⟩,
  -- encrypted_extensions
  ⟨Mutual_Authentication_Agreement.deep.rules[17],
    ⟨[("S","bob"),("C","alice")],
    [],
    [("tid",nonce 4),("prev_messages",v27),("prev_nc",nonce 2),("prev_ns",nonce 5),
     ("prev_g",publicName "group1"),("prev_sg",publicName "group1"),("prev_y",nonce 6),("prev_gx",v4),
     ("prev_gy",v18),("prev_gxy",v28),("prev_psk_ke_mode",publicName "na"),("prev_es",v26),
     ("prev_hs",v29),("prev_ms",v30),("prev_hs_keyc",v35),("prev_hs_keys",v38),
     ("prev_auth_status",v16)]⟩, [1]⟩,
  -- in_out
  ⟨Mutual_Authentication_Agreement.deep.rules[35],
    ⟨[],
    [],
    [("m",v40)]⟩, [1]⟩,
  -- recv_encrypted_extensions
  ⟨Mutual_Authentication_Agreement.deep.rules[6],
    ⟨[("C","alice"),("S","bob")],
    [],
    [("tid",nonce 2),("prev_messages",v27),("prev_nc",nonce 2),("prev_ns",nonce 5),
     ("prev_g",publicName "group1"),("prev_sg",v1),("prev_x",nonce 3),("prev_gx",v4),
     ("prev_gy",v18),("prev_gxy",v28),("prev_psk_ke_mode",publicName "na"),("prev_es",v26),
     ("prev_hs",v29),("prev_ms",v30),("prev_hs_keyc",v35),("prev_hs_keys",v38),
     ("prev_auth_status",v16)]⟩, [2, 0]⟩,
  -- certificate_request
  ⟨Mutual_Authentication_Agreement.deep.rules[18],
    ⟨[("S","bob"),("C","alice")],
    [],
    [("tid",nonce 4),("prev_messages",v41),("prev_nc",nonce 2),("prev_ns",nonce 5),
     ("prev_g",publicName "group1"),("prev_sg",publicName "group1"),("prev_y",nonce 6),("prev_gx",v4),
     ("prev_gy",v18),("prev_gxy",v28),("prev_es",v26),("prev_hs",v29),
     ("prev_ms",v30),("prev_hs_keyc",v35),("prev_hs_keys",v38),("prev_auth_status",v16)]⟩, [1]⟩,
  -- in_out
  ⟨Mutual_Authentication_Agreement.deep.rules[35],
    ⟨[],
    [],
    [("m",v43)]⟩, [1]⟩,
  -- recv_certificate_request
  ⟨Mutual_Authentication_Agreement.deep.rules[7],
    ⟨[("C","alice"),("S","bob")],
    [],
    [("tid",nonce 2),("prev_messages",v41),("prev_nc",nonce 2),("prev_ns",nonce 5),
     ("prev_g",publicName "group1"),("prev_sg",v1),("prev_x",nonce 3),("prev_gx",v4),
     ("prev_gy",v18),("prev_gxy",v28),("prev_es",v26),("prev_hs",v29),
     ("prev_ms",v30),("prev_hs_keyc",v35),("prev_hs_keys",v38),("prev_auth_status",v16)]⟩, [2, 0]⟩,
  -- server_auth
  ⟨Mutual_Authentication_Agreement.deep.rules[20],
    ⟨[("S","bob"),("C","alice")],
    [],
    [("tid",nonce 4),("prev_messages",v44),("prev_nc",nonce 2),("prev_ns",nonce 5),
     ("prev_g",publicName "group1"),("prev_sg",publicName "group1"),("prev_y",nonce 6),("prev_gx",v4),
     ("prev_gy",v18),("prev_gxy",v28),("prev_psk_ke_mode",publicName "na"),("prev_es",v26),
     ("prev_hs",v29),("prev_ms",v30),("prev_hs_keyc",v35),("prev_hs_keys",v38),
     ("prev_auth_status",v16),("prev_cert_req",publicName "1")]⟩, [1, 4]⟩,
  -- in_out
  ⟨Mutual_Authentication_Agreement.deep.rules[35],
    ⟨[],
    [],
    [("m",v64)]⟩, [2]⟩,
  -- recv_server_auth
  ⟨Mutual_Authentication_Agreement.deep.rules[9],
    ⟨[("C","alice"),("S","bob")],
    [],
    [("tid",nonce 2),("prev_messages",v44),("prev_nc",nonce 2),("prev_ns",nonce 5),
     ("prev_g",publicName "group1"),("prev_sg",v1),("prev_x",nonce 3),("prev_gx",v4),
     ("prev_gy",v18),("prev_gxy",v28),("prev_es",v26),("prev_hs",v29),
     ("prev_ms",v30),("prev_hs_keyc",v35),("prev_hs_keys",v38),("prev_auth_status",v16),
     ("prev_cert_req",publicName "1"),("signature",v51),("verify_data",v60)]⟩, [4, 7, 0]⟩,
  -- client_auth_cert
  ⟨Mutual_Authentication_Agreement.deep.rules[11],
    ⟨[("C","alice"),("S","bob")],
    [("ltkC",1)],
    [("tid",nonce 2),("prev_messages",v65),("prev_nc",nonce 2),("prev_ns",nonce 5),
     ("prev_g",publicName "group1"),("prev_sg",v1),("prev_x",nonce 3),("prev_gx",v4),
     ("prev_gy",v18),("prev_gxy",v28),("prev_es",v26),("prev_hs",v29),
     ("prev_ms",v30),("prev_cats",v68),("prev_sats",v70),("prev_hs_keyc",v35),
     ("prev_hs_keys",v38),("prev_auth_status",v71),("prev_ems",v73)]⟩, [0, 5]⟩,
  -- in_out
  ⟨Mutual_Authentication_Agreement.deep.rules[35],
    ⟨[],
    [],
    [("m",v92)]⟩, [1]⟩,
  -- recv_client_auth_cert
  ⟨Mutual_Authentication_Agreement.deep.rules[22],
    ⟨[("S","bob"),("C","alice")],
    [("ltkC",1)],
    [("tid",nonce 4),("prev_messages",v65),("prev_nc",nonce 2),("prev_ns",nonce 5),
     ("prev_g",publicName "group1"),("prev_sg",publicName "group1"),("prev_y",nonce 6),("prev_gx",v4),
     ("prev_gy",v18),("prev_gxy",v28),("prev_psk_ke_mode",publicName "na"),("prev_es",v26),
     ("prev_hs",v29),("prev_ms",v30),("prev_cats",v68),("prev_sats",v70),
     ("prev_hs_keyc",v35),("prev_hs_keys",v38),("prev_auth_status",v93),("prev_ems",v73),
     ("signature",v80),("verify_data",v88)]⟩, [6, 8, 0]⟩,
  -- send
  ⟨Mutual_Authentication_Agreement.deep.rules[23],
    ⟨[("actor","alice"),("peer","bob")],
    [("tid",2),("data",7)],
    [("auth_status",v94),("app_key_out",v96)]⟩, [4, 12]⟩,
  -- in_out
  ⟨Mutual_Authentication_Agreement.deep.rules[35],
    ⟨[],
    [],
    [("m",v98)]⟩, [1]⟩,
  -- recv
  ⟨Mutual_Authentication_Agreement.deep.rules[24],
    ⟨[("actor","bob"),("peer","alice")],
    [("tid",4)],
    [("auth_status",v94),("app_key_in",v96),("data",nonce 7)]⟩, [3, 0]⟩,
  -- send
  ⟨Mutual_Authentication_Agreement.deep.rules[23],
    ⟨[("actor","bob"),("peer","alice")],
    [("tid",4),("data",8)],
    [("auth_status",v93),("app_key_out",v99)]⟩, [8, 11]⟩,
  -- in_out
  ⟨Mutual_Authentication_Agreement.deep.rules[35],
    ⟨[],
    [],
    [("m",v101)]⟩, [1]⟩,
  -- recv
  ⟨Mutual_Authentication_Agreement.deep.rules[24],
    ⟨[("actor","alice"),("peer","bob")],
    [("tid",2)],
    [("auth_status",v71),("app_key_in",v99),("data",nonce 8)]⟩, [8, 0]⟩]

theorem enabled : ready [] plan := by
  refine ⟨trivial,?_⟩
  refine ⟨trivial,?_⟩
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
  refine ⟨⟨rfl,rfl,rfl,trivial⟩,?_⟩
  refine ⟨⟨rfl,rfl,trivial⟩,?_⟩
  refine ⟨⟨rfl,trivial⟩,?_⟩
  refine ⟨⟨rfl,rfl,trivial⟩,?_⟩
  refine ⟨⟨rfl,trivial⟩,?_⟩
  refine ⟨⟨congrArg (fun z => some (row "State_C2a"
        [cls (.fresh 2),lit "alice",lit "bob",lit "0",cls v27.val,cls (.fresh 2),cls (.fresh 5),lit "group1",cls v1.val,lit "0",cls (.fresh 3),lit "0",cls v4.val,cls v18.val,
         z,lit "na",lit "0",lit "0",cls v26.val,lit "0",lit "0",lit "0",lit "0",lit "0",lit "0",cls v16.val,lit "0",lit "0",lit "0"]))
      (SampleEquations.exchange SampleEquations.g (.fresh 6) (.fresh 3)),trivial⟩,?_⟩
  refine ⟨⟨rfl,trivial⟩,?_⟩
  refine ⟨⟨rfl,trivial⟩,?_⟩
  refine ⟨⟨rfl,rfl,trivial⟩,?_⟩
  refine ⟨⟨rfl,trivial⟩,?_⟩
  refine ⟨⟨rfl,trivial⟩,?_⟩
  refine ⟨⟨rfl,rfl,trivial⟩,?_⟩
  refine ⟨⟨rfl,rfl,trivial⟩,?_⟩
  refine ⟨⟨rfl,trivial⟩,?_⟩
  refine ⟨⟨rfl,rfl,rfl,trivial⟩,?_⟩
  refine ⟨⟨rfl,rfl,trivial⟩,?_⟩
  refine ⟨⟨rfl,trivial⟩,?_⟩
  refine ⟨⟨rfl,rfl,rfl,trivial⟩,?_⟩
  refine ⟨⟨rfl,rfl,trivial⟩,?_⟩
  refine ⟨⟨rfl,trivial⟩,?_⟩
  refine ⟨⟨rfl,rfl,trivial⟩,?_⟩
  refine ⟨⟨rfl,rfl,trivial⟩,?_⟩
  refine ⟨⟨rfl,trivial⟩,?_⟩
  refine ⟨⟨rfl,rfl,trivial⟩,?_⟩
  exact trivial

theorem membership : included Mutual_Authentication_Agreement.deep plan := by
  refine ⟨List.mem_append_right _ (.head _),?_⟩
  refine ⟨List.mem_append_right _ (.head _),?_⟩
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
  refine ⟨List.getElem_mem (n := 35) (by decide),?_⟩
  refine ⟨List.getElem_mem (n := 13) (by decide),?_⟩
  refine ⟨List.getElem_mem (n := 15) (by decide),?_⟩
  refine ⟨List.getElem_mem (n := 35) (by decide),?_⟩
  refine ⟨List.getElem_mem (n := 4) (by decide),?_⟩
  refine ⟨List.getElem_mem (n := 16) (by decide),?_⟩
  refine ⟨List.getElem_mem (n := 5) (by decide),?_⟩
  refine ⟨List.getElem_mem (n := 17) (by decide),?_⟩
  refine ⟨List.getElem_mem (n := 35) (by decide),?_⟩
  refine ⟨List.getElem_mem (n := 6) (by decide),?_⟩
  refine ⟨List.getElem_mem (n := 18) (by decide),?_⟩
  refine ⟨List.getElem_mem (n := 35) (by decide),?_⟩
  refine ⟨List.getElem_mem (n := 7) (by decide),?_⟩
  refine ⟨List.getElem_mem (n := 20) (by decide),?_⟩
  refine ⟨List.getElem_mem (n := 35) (by decide),?_⟩
  refine ⟨List.getElem_mem (n := 9) (by decide),?_⟩
  refine ⟨List.getElem_mem (n := 11) (by decide),?_⟩
  refine ⟨List.getElem_mem (n := 35) (by decide),?_⟩
  refine ⟨List.getElem_mem (n := 22) (by decide),?_⟩
  refine ⟨List.getElem_mem (n := 23) (by decide),?_⟩
  refine ⟨List.getElem_mem (n := 35) (by decide),?_⟩
  refine ⟨List.getElem_mem (n := 24) (by decide),?_⟩
  refine ⟨List.getElem_mem (n := 23) (by decide),?_⟩
  refine ⟨List.getElem_mem (n := 35) (by decide),?_⟩
  refine ⟨List.getElem_mem (n := 24) (by decide),?_⟩
  exact trivial

theorem numbering : numbered 0 plan := by
  refine ⟨.inr rfl,?_⟩
  refine ⟨.inr rfl,?_⟩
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
  refine ⟨.inl (by decide +kernel),?_⟩
  refine ⟨.inl (by decide +kernel),?_⟩
  exact trivial

theorem isTrace : IsTrace sig (theory Mutual_Authentication_Agreement.deep).protocolAndDeductionRules (Itinerary.trace plan) :=
  legal membership enabled numbering

#tamarin_check_axioms isTrace

theorem rowsEq : table plan "Eq" =
    [(tick 15,[lit "group1",lit "group1"]),
      (tick 26,[lit "na",lit "na"]),
      (tick 28,[lit "na",lit "na"]),
      (tick 28,[cls v102.val,cls v103.val]),
      (tick 28,[cls v60.val,cls v60.val]),
      (tick 31,[cls v104.val,cls v103.val]),
      (tick 31,[cls v88.val,cls v88.val])] := rfl

theorem rowsNeq : table plan "Neq" =
    [(tick 11,[lit "group1",lit "group2"]),
      (tick 14,[lit "group1",lit "group2"]),
      (tick 15,[cls v4.val,lit "group1"]),
      (tick 15,[cls v28.val,lit "group1"]),
      (tick 17,[cls v18.val,lit "group1"]),
      (tick 17,[cls v105.val,lit "group1"])] := rfl

theorem rowsGenLtk : table plan "GenLtk" =
    [(tick 9,[lit "bob",cls (.fresh 0)]),
      (tick 10,[lit "alice",cls (.fresh 1)])] := rfl

theorem rowsStart : table plan "Start" =
    [(tick 11,[cls (.fresh 2),lit "alice",lit "client"]),
      (tick 12,[cls (.fresh 4),lit "bob",lit "server"])] := rfl

theorem rowsCIdentity : table plan "CIdentity" =
    [(tick 28,[cls (.fresh 2),lit "alice",lit "client",cls v106.val]),
      (tick 31,[cls (.fresh 4),lit "bob",lit "server",cls v107.val])] := rfl

theorem rowsSendData : table plan "SendData" =
    [(tick 32,[cls (.fresh 2),lit "alice",lit "bob",cls v94.val,cls (.fresh 7)]),
      (tick 35,[cls (.fresh 4),lit "bob",lit "alice",cls v93.val,cls (.fresh 8)])] := rfl

theorem rowsRecvData : table plan "RecvData" =
    [(tick 34,[cls (.fresh 4),lit "bob",lit "alice",cls v94.val,cls (.fresh 7)]),
      (tick 37,[cls (.fresh 2),lit "alice",lit "bob",cls v71.val,cls (.fresh 8)])] := rfl

end TLS13Draft21.MutualSession
