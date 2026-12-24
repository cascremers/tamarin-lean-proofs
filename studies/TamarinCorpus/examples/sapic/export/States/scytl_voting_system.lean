-- The theory of `examples/sapic/export/States/scytl-voting-system.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `scytl-voting-system.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory Scytl_Voting_System

begin

// Function signature and definition of the equational theory E

builtins: dest-pairing
functions: cc/1 [private], check/2, cut/1, dec/2, enc/3, f/2,
           get_id/1, get_message/1, get_w/2, h/1,
           honest/1 [private], pair/2, phi/1, pk/1, pub/1, sign/2,
           sk/1 [private], true/0, v/1,
           verifE/2 [destructor], verifP/6 [destructor], verifS/3 [destructor], w/2,
           zkp/7
equations:
    check(pub(Skey), sign(Skey, M)) = M,
    dec(Skey, enc(pub(Skey), M, R)) = M,
    fst(<x.1, x.2>) = x.1,
    get_id(pub(sk(Id))) = Id,
    get_message(sign(Skey, M)) = M,
    get_w(w(Skey, V), Skey) = V,
    pk(id) = pub(sk(id)),
    snd(<x.1, x.2>) = x.2,
    verifE(pkey, enc(pkey, m, r)) = true,
    verifP(Pke, pub(Skid), enc(Pke, phi(v1), R),
           cut(enc(Pke, phi(w(Skid, v1)), R)), w(Skid, v1),
           zkp(Pke, pub(Skid), enc(Pke, phi(v1), R),
               cut(enc(Pke, phi(w(Skid, v1)), R)), w(Skid, v1), R, Skid))
  = true,
    verifP(Pke, pub(Skid), enc(Pke, phi(v1), R),
           cut(enc(Pke, phi(w(Skid, v1)), R)), w(Skid, v1),
           zkp(Pke, pub(Skid), enc(Pke, phi(v1), R),
               w(Skid, cut(enc(Pke, phi(v1), R))), w(Skid, v1), R, Skid))
  = true,
    verifP(Pke, pub(Skid), enc(Pke, phi(v1), R),
           w(Skid, cut(enc(Pke, phi(v1), R))), w(Skid, v1),
           zkp(Pke, pub(Skid), enc(Pke, phi(v1), R),
               cut(enc(Pke, phi(w(Skid, v1)), R)), w(Skid, v1), R, Skid))
  = true,
    verifP(Pke, pub(Skid), enc(Pke, phi(v1), R),
           w(Skid, cut(enc(Pke, phi(v1), R))), w(Skid, v1),
           zkp(Pke, pub(Skid), enc(Pke, phi(v1), R),
               w(Skid, cut(enc(Pke, phi(v1), R))), w(Skid, v1), R, Skid))
  = true,
    verifS(pub(skey), m, sign(skey, m)) = true

heuristic: p

section{* Scytl Voting System *}

lemma exists_vote:
  exists-trace "∃ Id B1 #i. InsertBB( Id, B1 ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ Id B1 #i. (InsertBB( Id, B1 ) @ #i)"
*/
by sorry

lemma exists_hu:
  exists-trace "∃ Id2 K2 T_J #i. HappyUser( Id2, K2, T_J ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ Id2 K2 T_J #i. (HappyUser( Id2, K2, T_J ) @ #i)"
*/
by sorry

lemma exists_honest_hv:
  exists-trace
  "∃ Pke K1 Sks Id1 B3 FC1 CRFid1 #i.
    HasVoted( Pke, K1, Sks, honest(Id1), B3, FC1, CRFid1 ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ Pke K1 Sks Id1 B3 FC1 CRFid1 #i.
  (HasVoted( Pke, K1, Sks, honest(Id1), B3, FC1, CRFid1 ) @ #i)"
*/
by sorry

lemma single_vote:
  all-traces
  "∀ Id B1 B2 #i #j.
    ((InsertBB( Id, B1 ) @ #i) ∧ (InsertBB( Id, B2 ) @ #j)) ⇒ (B1 = B2)"
/*
guarded formula characterizing all counter-examples:
"∃ Id B1 B2 #i #j.
  (InsertBB( Id, B1 ) @ #i) ∧ (InsertBB( Id, B2 ) @ #j) ∧ ¬(B1 = B2)"
*/
by sorry

lemma cast_as_intended:
  all-traces
  "∀ Pke K1 Sks Id1 B3 FC1 CRFid1 #i.
    (HasVoted( Pke, K1, Sks, honest(Id1), B3, FC1, CRFid1 ) @ #i) ⇒
    (∃ Z_J C W1 EC0 P1 R #j.
      ((Confirmed( honest(Id1), K1, Z_J ) @ #j) ∧
       (B3 = <C, W1, EC0, pub(sk(honest(Id1))), P1>)) ∧
      (C = enc(Pke, phi(v(Z_J)), R)))"
/*
guarded formula characterizing all counter-examples:
"∃ Pke K1 Sks Id1 B3 FC1 CRFid1 #i.
  (HasVoted( Pke, K1, Sks, honest(Id1), B3, FC1, CRFid1 ) @ #i)
 ∧
  ∀ Z_J C W1 EC0 P1 R #j.
   (Confirmed( honest(Id1), K1, Z_J ) @ #j) ∧
   (B3 = <C, W1, EC0, pub(sk(honest(Id1))), P1>) ∧
   (C = enc(Pke, phi(v(Z_J)), R))
  ⇒
   ⊥"
*/
by sorry

lemma tallied_as_cast:
  all-traces
  "∀ Id2 K2 T_J #i.
    (HappyUser( Id2, K2, T_J ) @ #i) ⇒
    (∃ Pke Sks B4 FC2 CRFid2 C2 W2 EC1 EC2 P2 R #j.
      (((((((HasVoted( Pke, K2, Sks, Id2, B4, FC2, CRFid2 ) @ #j) ∧
            (B4 = <C2, W2, EC1, pub(sk(Id2)), P2>)) ∧
           (C2 = enc(Pke, phi(v(T_J)), R))) ∧
          (W2 = w(sk(Id2), v(T_J)))) ∧
         ((EC1 = w(sk(Id2), cut(enc(Pke, phi(v(T_J)), R)))) ∨
          (EC1 = cut(enc(Pke, phi(w(sk(Id2), v(T_J))), R))))) ∧
        (P2 = zkp(Pke, pub(sk(Id2)), C2, EC2, W2, R, sk(Id2)))) ∧
       ((EC2 = w(sk(Id2), cut(enc(Pke, phi(v(T_J)), R)))) ∨
        (EC2 = cut(enc(Pke, phi(w(sk(Id2), v(T_J))), R))))) ∧
      (CRFid2 = sign(Sks, FC2)))"
/*
guarded formula characterizing all counter-examples:
"∃ Id2 K2 T_J #i.
  (HappyUser( Id2, K2, T_J ) @ #i)
 ∧
  ∀ Pke Sks B4 FC2 CRFid2 C2 W2 EC1 EC2 P2 R #j.
   (HasVoted( Pke, K2, Sks, Id2, B4, FC2, CRFid2 ) @ #j) ∧
   (B4 = <C2, W2, EC1, pub(sk(Id2)), P2>) ∧
   (C2 = enc(Pke, phi(v(T_J)), R)) ∧
   (W2 = w(sk(Id2), v(T_J))) ∧
   (P2 = zkp(Pke, pub(sk(Id2)), C2, EC2, W2, R, sk(Id2))) ∧
   (CRFid2 = sign(Sks, FC2))
  ⇒
   (((¬(EC1 = w(sk(Id2), cut(enc(Pke, phi(v(T_J)), R))))) ∧
     (¬(EC1 = cut(enc(Pke, phi(w(sk(Id2), v(T_J))), R))))) ∨
    ((¬(EC2 = w(sk(Id2), cut(enc(Pke, phi(v(T_J)), R))))) ∧
     (¬(EC2 = cut(enc(Pke, phi(w(sk(Id2), v(T_J))), R))))))"
*/
by sorry

// process: new election.1;
rule (modulo E) Init[color=#ffffff,
                     issapicrule, role='Process']:
   [ ] --[ Init( ) ]-> [ State_( ) ]

// process: new election.1;
rule (modulo E) newelection_0_[color=#ffffff,
                               issapicrule, role='Process']:
   [ State_( ), Fr( election.1 ) ] --> [ State_1( election.1 ) ]

// process: out(election.1);
rule (modulo E) outelection_0_1[color=#ffffff, issapicrule, role='Process']:
   [ State_1( election.1 ) ]
  -->
   [ State_11( election.1 ), Out( election.1 ) ]

// process: new signature.1;
rule (modulo E) newsignature_0_11[color=#ffffff, issapicrule, role='Process']:
   [ State_11( election.1 ), Fr( signature.1 ) ]
  -->
   [ State_111( election.1, signature.1 ) ]

// process: out(signature.1);
rule (modulo E) outsignature_0_111[color=#ffffff, issapicrule, role='Process']:
   [ State_111( election.1, signature.1 ) ]
  -->
   [ State_1111( election.1, signature.1 ), Out( signature.1 ) ]

// process: new globalCGKP.1;
rule (modulo E) newglobalCGKP_0_1111[color=#ffffff, issapicrule, role='Process']:
   [ State_1111( election.1, signature.1 ), Fr( globalCGKP.1 ) ]
  -->
   [ State_11111( election.1, globalCGKP.1, signature.1 ) ]

// process: out(globalCGKP.1);
rule (modulo E) outglobalCGKP_0_11111[color=#ffffff, issapicrule, role='Process']:
   [ State_11111( election.1, globalCGKP.1, signature.1 ) ]
  -->
   [
   State_111111( election.1, globalCGKP.1, signature.1 ),
   Out( globalCGKP.1 )
   ]

// process: new j.1;
rule (modulo E) newj_0_111111[color=#ffffff,
                              issapicrule, role='Process']:
   [ State_111111( election.1, globalCGKP.1, signature.1 ), Fr( j.1 ) ]
  -->
   [ State_1111111( election.1, globalCGKP.1, j.1, signature.1 ) ]

// process: new a1.1;
rule (modulo E) newa_0_1111111[color=#ffffff,
                               issapicrule, role='Process']:
   [ State_1111111( election.1, globalCGKP.1, j.1, signature.1 ), Fr( a1.1 )
   ]
  -->
   [ State_11111111( a1.1, election.1, globalCGKP.1, j.1, signature.1 ) ]

// process: out(<j.1, a1.1>);
rule (modulo E) outja_0_11111111[color=#ffffff, issapicrule, role='Process']:
   [ State_11111111( a1.1, election.1, globalCGKP.1, j.1, signature.1 ) ]
  -->
   [
   State_111111111( a1.1, election.1, globalCGKP.1, j.1, signature.1 ),
   Out( <j.1, a1.1> )
   ]

// process: new mAC1.1;
rule (modulo E) newmAC_0_111111111[color=#ffffff,
                                   issapicrule, role='Process']:
   [
   State_111111111( a1.1, election.1, globalCGKP.1, j.1, signature.1 ),
   Fr( mAC1.1 )
   ]
  -->
   [
   State_1111111111( a1.1, election.1, globalCGKP.1, j.1, mAC1.1,
                     signature.1
   )
   ]

// process: new mAC2.1;
rule (modulo E) newmAC_0_1111111111[color=#ffffff,
                                    issapicrule, role='Process']:
   [
   State_1111111111( a1.1, election.1, globalCGKP.1, j.1, mAC1.1,
                     signature.1
   ),
   Fr( mAC2.1 )
   ]
  -->
   [
   State_11111111111( a1.1, election.1, globalCGKP.1, j.1, mAC1.1, mAC2.1,
                      signature.1
   )
   ]

// process: new mCA1.1;
rule (modulo E) newmCA_0_11111111111[color=#ffffff, issapicrule, role='Process']:
   [
   State_11111111111( a1.1, election.1, globalCGKP.1, j.1, mAC1.1, mAC2.1,
                      signature.1
   ),
   Fr( mCA1.1 )
   ]
  -->
   [
   State_111111111111( a1.1, election.1, globalCGKP.1, j.1, mAC1.1, mAC2.1,
                       mCA1.1, signature.1
   )
   ]

// process: new mCA2.1;
rule (modulo E) newmCA_0_111111111111[color=#ffffff, issapicrule, role='Process']:
   [
   State_111111111111( a1.1, election.1, globalCGKP.1, j.1, mAC1.1, mAC2.1,
                       mCA1.1, signature.1
   ),
   Fr( mCA2.1 )
   ]
  -->
   [
   State_1111111111111( a1.1, election.1, globalCGKP.1, j.1, mAC1.1, mAC2.1,
                        mCA1.1, mCA2.1, signature.1
   )
   ]

// process: out(<mAC1.1, mAC2.1, mCA1.1, mCA2.1>);
rule (modulo E) outmACmACmCAmCA_0_1111111111111[color=#ffffff, issapicrule,
                                                role='Process']:
   [
   State_1111111111111( a1.1, election.1, globalCGKP.1, j.1, mAC1.1, mAC2.1,
                        mCA1.1, mCA2.1, signature.1
   )
   ]
  -->
   [
   State_11111111111111( a1.1, election.1, globalCGKP.1, j.1, mAC1.1,
                         mAC2.1, mCA1.1, mCA2.1, signature.1
   ),
   Out( <mAC1.1, mAC2.1, mCA1.1, mCA2.1> )
   ]

// process: out(<pub(sk(election.1)), pub(sk(signature.1))>);
rule (modulo E) outpubskelectionpubsksignature_0_11111111111111[color=#ffffff,
                                                                issapicrule, role='Process']:
   [
   State_11111111111111( a1.1, election.1, globalCGKP.1, j.1, mAC1.1,
                         mAC2.1, mCA1.1, mCA2.1, signature.1
   )
   ]
  -->
   [
   State_111111111111111( a1.1, election.1, globalCGKP.1, j.1, mAC1.1,
                          mAC2.1, mCA1.1, mCA2.1, signature.1
   ),
   Out( <pub(sk(election.1)), pub(sk(signature.1))> )
   ]

// process: new locktb.1;
rule (modulo E) newlocktb_0_111111111111111[color=#ffffff, issapicrule, role='Process']:
   [
   State_111111111111111( a1.1, election.1, globalCGKP.1, j.1, mAC1.1,
                          mAC2.1, mCA1.1, mCA2.1, signature.1
   ),
   Fr( locktb.1 )
   ]
  -->
   [
   State_1111111111111111( a1.1, election.1, globalCGKP.1, j.1, locktb.1,
                           mAC1.1, mAC2.1, mCA1.1, mCA2.1, signature.1
   )
   ]

// process: |
rule (modulo E) p_0_1111111111111111[color=#ffffff,
                                     issapicrule, role='Process']:
   [
   State_1111111111111111( a1.1, election.1, globalCGKP.1, j.1, locktb.1,
                           mAC1.1, mAC2.1, mCA1.1, mCA2.1, signature.1
   )
   ]
  -->
   [
   State_11111111111111111( a1.1, election.1, globalCGKP.1, j.1, locktb.1,
                            mAC1.1, mAC2.1, mCA1.1, mCA2.1, signature.1
   ),
   State_11111111111111112( a1.1, election.1, globalCGKP.1, j.1, locktb.1,
                            mAC1.1, mAC2.1, mCA1.1, mCA2.1, signature.1
   )
   ]

// process: |
rule (modulo E) p_0_11111111111111111[color=#ffffff,
                                      issapicrule, role='Process']:
   [
   State_11111111111111111( a1.1, election.1, globalCGKP.1, j.1, locktb.1,
                            mAC1.1, mAC2.1, mCA1.1, mCA2.1, signature.1
   )
   ]
  -->
   [
   State_111111111111111111( a1.1, election.1, globalCGKP.1, j.1, locktb.1,
                             mAC1.1, mAC2.1, mCA1.1, mCA2.1, signature.1
   ),
   State_111111111111111112( a1.1, election.1, globalCGKP.1, j.1, locktb.1,
                             mAC1.1, mAC2.1, mCA1.1, mCA2.1, signature.1
   )
   ]

// process: !
rule (modulo E) p_0_111111111111111111[color=#ffffff,
                                       issapicrule, role='Process']:
   [
   State_111111111111111111( a1.1, election.1, globalCGKP.1, j.1, locktb.1,
                             mAC1.1, mAC2.1, mCA1.1, mCA2.1, signature.1
   )
   ]
  -->
   [
   !Semistate_1111111111111111111( a1.1, election.1, globalCGKP.1, j.1,
                                   locktb.1, mAC1.1, mAC2.1, mCA1.1, mCA2.1, signature.1
   )
   ]

// process: !
rule (modulo E) p_1_111111111111111111[color=#ffffff,
                                       issapicrule, role='Process']:
   [
   !Semistate_1111111111111111111( a1.1, election.1, globalCGKP.1, j.1,
                                   locktb.1, mAC1.1, mAC2.1, mCA1.1, mCA2.1, signature.1
   )
   ]
  -->
   [
   State_1111111111111111111( a1.1, election.1, globalCGKP.1, j.1, locktb.1,
                              mAC1.1, mAC2.1, mCA1.1, mCA2.1, signature.1
   )
   ]

// process: in(X_J.1);
rule (modulo E) inXJ_0_1111111111111111111[color=#ffffff, issapicrule, role='Process']:
   [
   State_1111111111111111111( a1.1, election.1, globalCGKP.1, j.1, locktb.1,
                              mAC1.1, mAC2.1, mCA1.1, mCA2.1, signature.1
   ),
   In( X_J.1 )
   ]
  -->
   [
   State_11111111111111111111( X_J.1, a1.1, election.1, globalCGKP.1, j.1,
                               locktb.1, mAC1.1, mAC2.1, mCA1.1, mCA2.1, signature.1
   )
   ]

// process: new id_seed.1;
rule (modulo E) newidseed_0_11111111111111111111[color=#ffffff, issapicrule, role='Process']:
   [
   State_11111111111111111111( X_J.1, a1.1, election.1, globalCGKP.1, j.1,
                               locktb.1, mAC1.1, mAC2.1, mCA1.1, mCA2.1, signature.1
   ),
   Fr( id_seed.1 )
   ]
  -->
   [
   State_111111111111111111111( X_J.1, a1.1, election.1, globalCGKP.1,
                                id_seed.1, j.1, locktb.1, mAC1.1, mAC2.1, mCA1.1, mCA2.1, signature.1
   )
   ]

// process: out(honest(id_seed.1));
rule (modulo E) outhonestidseed_0_111111111111111111111[color=#ffffff, issapicrule,
                                                        role='Process']:
   [
   State_111111111111111111111( X_J.1, a1.1, election.1, globalCGKP.1,
                                id_seed.1, j.1, locktb.1, mAC1.1, mAC2.1, mCA1.1, mCA2.1, signature.1
   )
   ]
  -->
   [
   State_1111111111111111111111( X_J.1, a1.1, election.1, globalCGKP.1,
                                 id_seed.1, j.1, locktb.1, mAC1.1, mAC2.1, mCA1.1, mCA2.1, signature.1
   ),
   Out( honest(id_seed.1) )
   ]

// process: Alice();
rule (modulo E) Alice_0_1111111111111111111111[color=#ffffff, issapicrule, role='Process']:
   [
   State_1111111111111111111111( X_J.1, a1.1, election.1, globalCGKP.1,
                                 id_seed.1, j.1, locktb.1, mAC1.1, mAC2.1, mCA1.1, mCA2.1, signature.1
   )
   ]
  -->
   [
   State_11111111111111111111111( X_J.1, a1.1, election.1, globalCGKP.1,
                                  id_seed.1, j.1, locktb.1, mAC1.1, mAC2.1, mCA1.1, mCA2.1, signature.1
   )
   ]

// process: out(<mAC1.1, honest(id_seed.1), sk(honest(id_seed.1)), pk(honest(id_seed.1)), X_J.1>);
rule (modulo E) outmAChonestidseedskhonestidseedpkhonestidseedXJ_0_11111111111111111111111[color=#408058,
                                                                                           issapicrule,
                                                                                           role='Alice']:
   [
   State_11111111111111111111111( X_J.1, a1.1, election.1, globalCGKP.1,
                                  id_seed.1, j.1, locktb.1, mAC1.1, mAC2.1, mCA1.1, mCA2.1, signature.1
   )
   ]
  -->
   [
   State_111111111111111111111111( X_J.1, a1.1, election.1, globalCGKP.1,
                                   id_seed.1, j.1, locktb.1, mAC1.1, mAC2.1, mCA1.1, mCA2.1, signature.1
   ),
   Out( <mAC1.1, honest(id_seed.1), sk(honest(id_seed.1)), 
         pk(honest(id_seed.1)), X_J.1>
   )
   ]

// process: in(<XmCA1.1, RC_Set.1>);
rule (modulo E) inXmCARCSet_0_111111111111111111111111[color=#408058, issapicrule,
                                                       role='Alice']:
   [
   State_111111111111111111111111( X_J.1, a1.1, election.1, globalCGKP.1,
                                   id_seed.1, j.1, locktb.1, mAC1.1, mAC2.1, mCA1.1, mCA2.1, signature.1
   ),
   In( <XmCA1.1, RC_Set.1> )
   ]
  -->
   [
   State_1111111111111111111111111( RC_Set.1, X_J.1, XmCA1.1, a1.1,
                                    election.1, globalCGKP.1, id_seed.1, j.1, locktb.1, mAC1.1, mAC2.1,
                                    mCA1.1, mCA2.1, signature.1
   )
   ]

// process: if XmCA1.1=mCA1.1
rule (modulo E) ifXmCAmCA_0_1111111111111111111111111[color=#408058, issapicrule, role='Alice']:
   [
   State_1111111111111111111111111( RC_Set.1, X_J.1, XmCA1.1, a1.1,
                                    election.1, globalCGKP.1, id_seed.1, j.1, locktb.1, mAC1.1, mAC2.1,
                                    mCA1.1, mCA2.1, signature.1
   )
   ]
  --[ Pred_Eq( XmCA1.1, mCA1.1 ) ]->
   [
   State_11111111111111111111111111( RC_Set.1, X_J.1, XmCA1.1, a1.1,
                                     election.1, globalCGKP.1, id_seed.1, j.1, locktb.1, mAC1.1, mAC2.1,
                                     mCA1.1, mCA2.1, signature.1
   )
   ]

// process: if XmCA1.1=mCA1.1
rule (modulo E) ifXmCAmCA_1_1111111111111111111111111[color=#408058, issapicrule, role='Alice']:
   [
   State_1111111111111111111111111( RC_Set.1, X_J.1, XmCA1.1, a1.1,
                                    election.1, globalCGKP.1, id_seed.1, j.1, locktb.1, mAC1.1, mAC2.1,
                                    mCA1.1, mCA2.1, signature.1
   )
   ]
  --[ Pred_Not_Eq( XmCA1.1, mCA1.1 ) ]->
   [
   State_11111111111111111111111112( RC_Set.1, X_J.1, XmCA1.1, a1.1,
                                     election.1, globalCGKP.1, id_seed.1, j.1, locktb.1, mAC1.1, mAC2.1,
                                     mCA1.1, mCA2.1, signature.1
   )
   ]

// process: if RC_Set.1=f(sk(globalCGKP.1), w(sk(honest(id_seed.1)), v(X_J.1)))
rule (modulo E) ifRCSetfskglobalCGKPwskhonestidseedvXJ_0_11111111111111111111111111[color=#408058,
                                                                                    issapicrule,
                                                                                    role='Alice']:
   [
   State_11111111111111111111111111( RC_Set.1, X_J.1, XmCA1.1, a1.1,
                                     election.1, globalCGKP.1, id_seed.1, j.1, locktb.1, mAC1.1, mAC2.1,
                                     mCA1.1, mCA2.1, signature.1
   )
   ]
  --[
  Pred_Eq( RC_Set.1,
           f(sk(globalCGKP.1), w(sk(honest(id_seed.1)), v(X_J.1)))
  )
  ]->
   [
   State_111111111111111111111111111( RC_Set.1, X_J.1, XmCA1.1, a1.1,
                                      election.1, globalCGKP.1, id_seed.1, j.1, locktb.1, mAC1.1, mAC2.1,
                                      mCA1.1, mCA2.1, signature.1
   )
   ]

// process: if RC_Set.1=f(sk(globalCGKP.1), w(sk(honest(id_seed.1)), v(X_J.1)))
rule (modulo E) ifRCSetfskglobalCGKPwskhonestidseedvXJ_1_11111111111111111111111111[color=#408058,
                                                                                    issapicrule,
                                                                                    role='Alice']:
   [
   State_11111111111111111111111111( RC_Set.1, X_J.1, XmCA1.1, a1.1,
                                     election.1, globalCGKP.1, id_seed.1, j.1, locktb.1, mAC1.1, mAC2.1,
                                     mCA1.1, mCA2.1, signature.1
   )
   ]
  --[
  Pred_Not_Eq( RC_Set.1,
               f(sk(globalCGKP.1), w(sk(honest(id_seed.1)), v(X_J.1)))
  )
  ]->
   [
   State_111111111111111111111111112( RC_Set.1, X_J.1, XmCA1.1, a1.1,
                                      election.1, globalCGKP.1, id_seed.1, j.1, locktb.1, mAC1.1, mAC2.1,
                                      mCA1.1, mCA2.1, signature.1
   )
   ]

// process: event Confirmed( honest(id_seed.1), sk(globalCGKP.1), X_J.1 );
rule (modulo E) eventConfirmedhonestidseedskglobalCGKPXJ_0_111111111111111111111111111[color=#408058,
                                                                                       issapicrule,
                                                                                       role='Alice']:
   [
   State_111111111111111111111111111( RC_Set.1, X_J.1, XmCA1.1, a1.1,
                                      election.1, globalCGKP.1, id_seed.1, j.1, locktb.1, mAC1.1, mAC2.1,
                                      mCA1.1, mCA2.1, signature.1
   )
   ]
  --[ Confirmed( honest(id_seed.1), sk(globalCGKP.1), X_J.1 ) ]->
   [
   State_1111111111111111111111111111( RC_Set.1, X_J.1, XmCA1.1, a1.1,
                                       election.1, globalCGKP.1, id_seed.1, j.1, locktb.1, mAC1.1, mAC2.1,
                                       mCA1.1, mCA2.1, signature.1
   )
   ]

// process: out(<mAC2.1, cc(honest(id_seed.1))>);
rule (modulo E) outmACcchonestidseed_0_1111111111111111111111111111[color=#408058,
                                                                    issapicrule, role='Alice']:
   [
   State_1111111111111111111111111111( RC_Set.1, X_J.1, XmCA1.1, a1.1,
                                       election.1, globalCGKP.1, id_seed.1, j.1, locktb.1, mAC1.1, mAC2.1,
                                       mCA1.1, mCA2.1, signature.1
   )
   ]
  -->
   [
   State_11111111111111111111111111111( RC_Set.1, X_J.1, XmCA1.1, a1.1,
                                        election.1, globalCGKP.1, id_seed.1, j.1, locktb.1, mAC1.1, mAC2.1,
                                        mCA1.1, mCA2.1, signature.1
   ),
   Out( <mAC2.1, cc(honest(id_seed.1))> )
   ]

// process: in(<XmCA2.1, offeredFC.1>);
rule (modulo E) inXmCAofferedFC_0_11111111111111111111111111111[color=#408058,
                                                                issapicrule, role='Alice']:
   [
   State_11111111111111111111111111111( RC_Set.1, X_J.1, XmCA1.1, a1.1,
                                        election.1, globalCGKP.1, id_seed.1, j.1, locktb.1, mAC1.1, mAC2.1,
                                        mCA1.1, mCA2.1, signature.1
   ),
   In( <XmCA2.1, offeredFC.1> )
   ]
  -->
   [
   State_111111111111111111111111111111( RC_Set.1, X_J.1, XmCA1.1, XmCA2.1,
                                         a1.1, election.1, globalCGKP.1, id_seed.1, j.1, locktb.1, mAC1.1,
                                         mAC2.1, mCA1.1, mCA2.1, offeredFC.1, signature.1
   )
   ]

// process: if XmCA2.1=mCA2.1
rule (modulo E) ifXmCAmCA_0_111111111111111111111111111111[color=#408058, issapicrule,
                                                           role='Alice']:
   [
   State_111111111111111111111111111111( RC_Set.1, X_J.1, XmCA1.1, XmCA2.1,
                                         a1.1, election.1, globalCGKP.1, id_seed.1, j.1, locktb.1, mAC1.1,
                                         mAC2.1, mCA1.1, mCA2.1, offeredFC.1, signature.1
   )
   ]
  --[ Pred_Eq( XmCA2.1, mCA2.1 ) ]->
   [
   State_1111111111111111111111111111111( RC_Set.1, X_J.1, XmCA1.1, XmCA2.1,
                                          a1.1, election.1, globalCGKP.1, id_seed.1, j.1, locktb.1, mAC1.1,
                                          mAC2.1, mCA1.1, mCA2.1, offeredFC.1, signature.1
   )
   ]

// process: if XmCA2.1=mCA2.1
rule (modulo E) ifXmCAmCA_1_111111111111111111111111111111[color=#408058, issapicrule,
                                                           role='Alice']:
   [
   State_111111111111111111111111111111( RC_Set.1, X_J.1, XmCA1.1, XmCA2.1,
                                         a1.1, election.1, globalCGKP.1, id_seed.1, j.1, locktb.1, mAC1.1,
                                         mAC2.1, mCA1.1, mCA2.1, offeredFC.1, signature.1
   )
   ]
  --[ Pred_Not_Eq( XmCA2.1, mCA2.1 ) ]->
   [
   State_1111111111111111111111111111112( RC_Set.1, X_J.1, XmCA1.1, XmCA2.1,
                                          a1.1, election.1, globalCGKP.1, id_seed.1, j.1, locktb.1, mAC1.1,
                                          mAC2.1, mCA1.1, mCA2.1, offeredFC.1, signature.1
   )
   ]

// process: if offeredFC.1=f(sk(globalCGKP.1), w(sk(honest(id_seed.1)), cc(honest(id_seed.1))))
rule (modulo E) ifofferedFCfskglobalCGKPwskhonestidseedcchonestidseed_0_1111111111111111111111111111111[color=#408058,
                                                                                                        issapicrule,
                                                                                                        role='Alice']:
   [
   State_1111111111111111111111111111111( RC_Set.1, X_J.1, XmCA1.1, XmCA2.1,
                                          a1.1, election.1, globalCGKP.1, id_seed.1, j.1, locktb.1, mAC1.1,
                                          mAC2.1, mCA1.1, mCA2.1, offeredFC.1, signature.1
   )
   ]
  --[
  Pred_Eq( offeredFC.1,
           f(sk(globalCGKP.1), w(sk(honest(id_seed.1)), cc(honest(id_seed.1))))
  )
  ]->
   [
   State_11111111111111111111111111111111( RC_Set.1, X_J.1, XmCA1.1,
                                           XmCA2.1, a1.1, election.1, globalCGKP.1, id_seed.1, j.1, locktb.1,
                                           mAC1.1, mAC2.1, mCA1.1, mCA2.1, offeredFC.1, signature.1
   )
   ]

// process: if offeredFC.1=f(sk(globalCGKP.1), w(sk(honest(id_seed.1)), cc(honest(id_seed.1))))
rule (modulo E) ifofferedFCfskglobalCGKPwskhonestidseedcchonestidseed_1_1111111111111111111111111111111[color=#408058,
                                                                                                        issapicrule,
                                                                                                        role='Alice']:
   [
   State_1111111111111111111111111111111( RC_Set.1, X_J.1, XmCA1.1, XmCA2.1,
                                          a1.1, election.1, globalCGKP.1, id_seed.1, j.1, locktb.1, mAC1.1,
                                          mAC2.1, mCA1.1, mCA2.1, offeredFC.1, signature.1
   )
   ]
  --[
  Pred_Not_Eq( offeredFC.1,
               f(sk(globalCGKP.1), w(sk(honest(id_seed.1)), cc(honest(id_seed.1))))
  )
  ]->
   [
   State_11111111111111111111111111111112( RC_Set.1, X_J.1, XmCA1.1,
                                           XmCA2.1, a1.1, election.1, globalCGKP.1, id_seed.1, j.1, locktb.1,
                                           mAC1.1, mAC2.1, mCA1.1, mCA2.1, offeredFC.1, signature.1
   )
   ]

// process: event HappyUser( honest(id_seed.1), sk(globalCGKP.1), X_J.1 );
rule (modulo E) eventHappyUserhonestidseedskglobalCGKPXJ_0_11111111111111111111111111111111[color=#408058,
                                                                                            issapicrule,
                                                                                            role='Alice']:
   [
   State_11111111111111111111111111111111( RC_Set.1, X_J.1, XmCA1.1,
                                           XmCA2.1, a1.1, election.1, globalCGKP.1, id_seed.1, j.1, locktb.1,
                                           mAC1.1, mAC2.1, mCA1.1, mCA2.1, offeredFC.1, signature.1
   )
   ]
  --[ HappyUser( honest(id_seed.1), sk(globalCGKP.1), X_J.1 ) ]->
   [
   State_111111111111111111111111111111111( RC_Set.1, X_J.1, XmCA1.1,
                                            XmCA2.1, a1.1, election.1, globalCGKP.1, id_seed.1, j.1, locktb.1,
                                            mAC1.1, mAC2.1, mCA1.1, mCA2.1, offeredFC.1, signature.1
   )
   ]

// process: 0
rule (modulo E) p_0_111111111111111111111111111111111[color=#408058, issapicrule, role='Alice']:
   [
   State_111111111111111111111111111111111( RC_Set.1, X_J.1, XmCA1.1,
                                            XmCA2.1, a1.1, election.1, globalCGKP.1, id_seed.1, j.1, locktb.1,
                                            mAC1.1, mAC2.1, mCA1.1, mCA2.1, offeredFC.1, signature.1
   )
   ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_11111111111111111111111111111112[color=#408058, issapicrule, role='Alice']:
   [
   State_11111111111111111111111111111112( RC_Set.1, X_J.1, XmCA1.1,
                                           XmCA2.1, a1.1, election.1, globalCGKP.1, id_seed.1, j.1, locktb.1,
                                           mAC1.1, mAC2.1, mCA1.1, mCA2.1, offeredFC.1, signature.1
   )
   ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_1111111111111111111111111111112[color=#408058, issapicrule, role='Alice']:
   [
   State_1111111111111111111111111111112( RC_Set.1, X_J.1, XmCA1.1, XmCA2.1,
                                          a1.1, election.1, globalCGKP.1, id_seed.1, j.1, locktb.1, mAC1.1,
                                          mAC2.1, mCA1.1, mCA2.1, offeredFC.1, signature.1
   )
   ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_111111111111111111111111112[color=#408058, issapicrule, role='Alice']:
   [
   State_111111111111111111111111112( RC_Set.1, X_J.1, XmCA1.1, a1.1,
                                      election.1, globalCGKP.1, id_seed.1, j.1, locktb.1, mAC1.1, mAC2.1,
                                      mCA1.1, mCA2.1, signature.1
   )
   ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_11111111111111111111111112[color=#408058, issapicrule, role='Alice']:
   [
   State_11111111111111111111111112( RC_Set.1, X_J.1, XmCA1.1, a1.1,
                                     election.1, globalCGKP.1, id_seed.1, j.1, locktb.1, mAC1.1, mAC2.1,
                                     mCA1.1, mCA2.1, signature.1
   )
   ]
  -->
   [ ]

// process: !
rule (modulo E) p_0_111111111111111112[color=#ffffff,
                                       issapicrule, role='Process']:
   [
   State_111111111111111112( a1.1, election.1, globalCGKP.1, j.1, locktb.1,
                             mAC1.1, mAC2.1, mCA1.1, mCA2.1, signature.1
   )
   ]
  -->
   [
   !Semistate_1111111111111111121( a1.1, election.1, globalCGKP.1, j.1,
                                   locktb.1, mAC1.1, mAC2.1, mCA1.1, mCA2.1, signature.1
   )
   ]

// process: !
rule (modulo E) p_1_111111111111111112[color=#ffffff,
                                       issapicrule, role='Process']:
   [
   !Semistate_1111111111111111121( a1.1, election.1, globalCGKP.1, j.1,
                                   locktb.1, mAC1.1, mAC2.1, mCA1.1, mCA2.1, signature.1
   )
   ]
  -->
   [
   State_1111111111111111121( a1.1, election.1, globalCGKP.1, j.1, locktb.1,
                              mAC1.1, mAC2.1, mCA1.1, mCA2.1, signature.1
   )
   ]

// process: in(Y_J.1);
rule (modulo E) inYJ_0_1111111111111111121[color=#ffffff, issapicrule, role='Process']:
   [
   State_1111111111111111121( a1.1, election.1, globalCGKP.1, j.1, locktb.1,
                              mAC1.1, mAC2.1, mCA1.1, mCA2.1, signature.1
   ),
   In( Y_J.1 )
   ]
  -->
   [
   State_11111111111111111211( Y_J.1, a1.1, election.1, globalCGKP.1, j.1,
                               locktb.1, mAC1.1, mAC2.1, mCA1.1, mCA2.1, signature.1
   )
   ]

// process: new eid.1;
rule (modulo E) neweid_0_11111111111111111211[color=#ffffff, issapicrule, role='Process']:
   [
   State_11111111111111111211( Y_J.1, a1.1, election.1, globalCGKP.1, j.1,
                               locktb.1, mAC1.1, mAC2.1, mCA1.1, mCA2.1, signature.1
   ),
   Fr( eid.1 )
   ]
  -->
   [
   State_111111111111111112111( Y_J.1, a1.1, eid.1, election.1,
                                globalCGKP.1, j.1, locktb.1, mAC1.1, mAC2.1, mCA1.1, mCA2.1, signature.1
   )
   ]

// process: out(eid.1);
rule (modulo E) outeid_0_111111111111111112111[color=#ffffff, issapicrule, role='Process']:
   [
   State_111111111111111112111( Y_J.1, a1.1, eid.1, election.1,
                                globalCGKP.1, j.1, locktb.1, mAC1.1, mAC2.1, mCA1.1, mCA2.1, signature.1
   )
   ]
  -->
   [
   State_1111111111111111121111( Y_J.1, a1.1, eid.1, election.1,
                                 globalCGKP.1, j.1, locktb.1, mAC1.1, mAC2.1, mCA1.1, mCA2.1, signature.1
   ),
   Out( eid.1 )
   ]

// process: out(<eid.1, sk(eid.1), f(sk(globalCGKP.1), w(sk(eid.1), v(Y_J.1))), f(sk(globalCGKP.1), w(sk(eid.1), cc(eid.1))), cc(eid.1)>);
rule (modulo E) outeidskeidfskglobalCGKPwskeidvYJfskglobalCGKPwskeidcceidcceid_0_1111111111111111121111[color=#ffffff,
                                                                                                        issapicrule,
                                                                                                        role='Process']:
   [
   State_1111111111111111121111( Y_J.1, a1.1, eid.1, election.1,
                                 globalCGKP.1, j.1, locktb.1, mAC1.1, mAC2.1, mCA1.1, mCA2.1, signature.1
   )
   ]
  -->
   [
   State_11111111111111111211111( Y_J.1, a1.1, eid.1, election.1,
                                  globalCGKP.1, j.1, locktb.1, mAC1.1, mAC2.1, mCA1.1, mCA2.1, signature.1
   ),
   Out( <eid.1, sk(eid.1), f(sk(globalCGKP.1), w(sk(eid.1), v(Y_J.1))), 
         f(sk(globalCGKP.1), w(sk(eid.1), cc(eid.1))), cc(eid.1)>
   )
   ]

// process: 0
rule (modulo E) p_0_11111111111111111211111[color=#ffffff,
                                            issapicrule, role='Process']:
   [
   State_11111111111111111211111( Y_J.1, a1.1, eid.1, election.1,
                                  globalCGKP.1, j.1, locktb.1, mAC1.1, mAC2.1, mCA1.1, mCA2.1, signature.1
   )
   ]
  -->
   [ ]

// process: !
rule (modulo E) p_0_11111111111111112[color=#ffffff,
                                      issapicrule, role='Process']:
   [
   State_11111111111111112( a1.1, election.1, globalCGKP.1, j.1, locktb.1,
                            mAC1.1, mAC2.1, mCA1.1, mCA2.1, signature.1
   )
   ]
  -->
   [
   !Semistate_111111111111111121( a1.1, election.1, globalCGKP.1, j.1,
                                  locktb.1, mAC1.1, mAC2.1, mCA1.1, mCA2.1, signature.1
   )
   ]

// process: !
rule (modulo E) p_1_11111111111111112[color=#ffffff,
                                      issapicrule, role='Process']:
   [
   !Semistate_111111111111111121( a1.1, election.1, globalCGKP.1, j.1,
                                  locktb.1, mAC1.1, mAC2.1, mCA1.1, mCA2.1, signature.1
   )
   ]
  -->
   [
   State_111111111111111121( a1.1, election.1, globalCGKP.1, j.1, locktb.1,
                             mAC1.1, mAC2.1, mCA1.1, mCA2.1, signature.1
   )
   ]

// process: Serv();
rule (modulo E) Serv_0_111111111111111121[color=#ffffff, issapicrule, role='Process']:
   [
   State_111111111111111121( a1.1, election.1, globalCGKP.1, j.1, locktb.1,
                             mAC1.1, mAC2.1, mCA1.1, mCA2.1, signature.1
   )
   ]
  -->
   [
   State_1111111111111111211( a1.1, election.1, globalCGKP.1, j.1, locktb.1,
                              mAC1.1, mAC2.1, mCA1.1, mCA2.1, signature.1
   )
   ]

// process: in(<ClientId.1, C.1, W.1, EC.1, PkId.1, P.1>);
rule (modulo E) inClientIdCWECPkIdP_0_1111111111111111211[color=#408079,
                                                          issapicrule, role='Serv']:
   [
   State_1111111111111111211( a1.1, election.1, globalCGKP.1, j.1, locktb.1,
                              mAC1.1, mAC2.1, mCA1.1, mCA2.1, signature.1
   ),
   In( <ClientId.1, C.1, W.1, EC.1, PkId.1, P.1> )
   ]
  -->
   [
   State_11111111111111112111( C.1, ClientId.1, EC.1, P.1, PkId.1, W.1,
                               a1.1, election.1, globalCGKP.1, j.1, locktb.1, mAC1.1, mAC2.1, mCA1.1,
                               mCA2.1, signature.1
   )
   ]

// process: if PkId.1=pk(ClientId.1)
rule (modulo E) ifPkIdpkClientId_0_11111111111111112111[color=#408079, issapicrule,
                                                        role='Serv']:
   [
   State_11111111111111112111( C.1, ClientId.1, EC.1, P.1, PkId.1, W.1,
                               a1.1, election.1, globalCGKP.1, j.1, locktb.1, mAC1.1, mAC2.1, mCA1.1,
                               mCA2.1, signature.1
   )
   ]
  --[ Pred_Eq( PkId.1, pk(ClientId.1) ) ]->
   [
   State_111111111111111121111( C.1, ClientId.1, EC.1, P.1, PkId.1, W.1,
                                a1.1, election.1, globalCGKP.1, j.1, locktb.1, mAC1.1, mAC2.1, mCA1.1,
                                mCA2.1, signature.1
   )
   ]

// process: if PkId.1=pk(ClientId.1)
rule (modulo E) ifPkIdpkClientId_1_11111111111111112111[color=#408079, issapicrule,
                                                        role='Serv']:
   [
   State_11111111111111112111( C.1, ClientId.1, EC.1, P.1, PkId.1, W.1,
                               a1.1, election.1, globalCGKP.1, j.1, locktb.1, mAC1.1, mAC2.1, mCA1.1,
                               mCA2.1, signature.1
   )
   ]
  --[ Pred_Not_Eq( PkId.1, pk(ClientId.1) ) ]->
   [
   State_111111111111111121112( C.1, ClientId.1, EC.1, P.1, PkId.1, W.1,
                                a1.1, election.1, globalCGKP.1, j.1, locktb.1, mAC1.1, mAC2.1, mCA1.1,
                                mCA2.1, signature.1
   )
   ]

// process: if verifP(pub(sk(election.1)), pk(ClientId.1), C.1, EC.1, W.1, P.1)=true
rule (modulo E) ifverifPpubskelectionpkClientIdCECWPtrue_0_111111111111111121111[color=#408079,
                                                                                 issapicrule, role='Serv']:
   [
   State_111111111111111121111( C.1, ClientId.1, EC.1, P.1, PkId.1, W.1,
                                a1.1, election.1, globalCGKP.1, j.1, locktb.1, mAC1.1, mAC2.1, mCA1.1,
                                mCA2.1, signature.1
   )
   ]
  --[
  Pred_Eq( verifP(pub(sk(election.1)), pk(ClientId.1), C.1, EC.1, W.1,
                  P.1),
           true
  )
  ]->
   [
   State_1111111111111111211111( C.1, ClientId.1, EC.1, P.1, PkId.1, W.1,
                                 a1.1, election.1, globalCGKP.1, j.1, locktb.1, mAC1.1, mAC2.1, mCA1.1,
                                 mCA2.1, signature.1
   )
   ]

// process: if verifP(pub(sk(election.1)), pk(ClientId.1), C.1, EC.1, W.1, P.1)=true
rule (modulo E) ifverifPpubskelectionpkClientIdCECWPtrue_1_111111111111111121111[color=#408079,
                                                                                 issapicrule, role='Serv']:
   [
   State_111111111111111121111( C.1, ClientId.1, EC.1, P.1, PkId.1, W.1,
                                a1.1, election.1, globalCGKP.1, j.1, locktb.1, mAC1.1, mAC2.1, mCA1.1,
                                mCA2.1, signature.1
   )
   ]
  --[
  Pred_Not_Eq( verifP(pub(sk(election.1)), pk(ClientId.1), C.1, EC.1, W.1,
                      P.1),
               true
  )
  ]->
   [
   State_1111111111111111211112( C.1, ClientId.1, EC.1, P.1, PkId.1, W.1,
                                 a1.1, election.1, globalCGKP.1, j.1, locktb.1, mAC1.1, mAC2.1, mCA1.1,
                                 mCA2.1, signature.1
   )
   ]

// process: if verifE(pub(sk(election.1)), C.1)=true
rule (modulo E) ifverifEpubskelectionCtrue_0_1111111111111111211111[color=#408079,
                                                                    issapicrule, role='Serv']:
   [
   State_1111111111111111211111( C.1, ClientId.1, EC.1, P.1, PkId.1, W.1,
                                 a1.1, election.1, globalCGKP.1, j.1, locktb.1, mAC1.1, mAC2.1, mCA1.1,
                                 mCA2.1, signature.1
   )
   ]
  --[ Pred_Eq( verifE(pub(sk(election.1)), C.1), true ) ]->
   [
   State_11111111111111112111111( C.1, ClientId.1, EC.1, P.1, PkId.1, W.1,
                                  a1.1, election.1, globalCGKP.1, j.1, locktb.1, mAC1.1, mAC2.1, mCA1.1,
                                  mCA2.1, signature.1
   )
   ]

// process: if verifE(pub(sk(election.1)), C.1)=true
rule (modulo E) ifverifEpubskelectionCtrue_1_1111111111111111211111[color=#408079,
                                                                    issapicrule, role='Serv']:
   [
   State_1111111111111111211111( C.1, ClientId.1, EC.1, P.1, PkId.1, W.1,
                                 a1.1, election.1, globalCGKP.1, j.1, locktb.1, mAC1.1, mAC2.1, mCA1.1,
                                 mCA2.1, signature.1
   )
   ]
  --[ Pred_Not_Eq( verifE(pub(sk(election.1)), C.1), true ) ]->
   [
   State_11111111111111112111112( C.1, ClientId.1, EC.1, P.1, PkId.1, W.1,
                                  a1.1, election.1, globalCGKP.1, j.1, locktb.1, mAC1.1, mAC2.1, mCA1.1,
                                  mCA2.1, signature.1
   )
   ]

// process: lock locktb.1;
rule (modulo E) locklocktb_0_11111111111111112111111[color=#408079, issapicrule, role='Serv']:
   [
   State_11111111111111112111111( C.1, ClientId.1, EC.1, P.1, PkId.1, W.1,
                                  a1.1, election.1, globalCGKP.1, j.1, locktb.1, mAC1.1, mAC2.1, mCA1.1,
                                  mCA2.1, signature.1
   ),
   Fr( lock )
   ]
  --[ Lock_0( '0', lock, locktb.1 ), Lock( '0', lock, locktb.1 ) ]->
   [
   State_111111111111111121111111( lock, C.1, ClientId.1, EC.1, P.1, PkId.1,
                                   W.1, a1.1, election.1, globalCGKP.1, j.1, locktb.1, mAC1.1, mAC2.1,
                                   mCA1.1, mCA2.1, signature.1
   )
   ]

// process: lookup ClientId.1 as otherB.1
rule (modulo E) lookupClientIdasotherB_0_111111111111111121111111[color=#408079,
                                                                  no_derivcheck, issapicrule, role='Serv']:
   [
   State_111111111111111121111111( lock, C.1, ClientId.1, EC.1, P.1, PkId.1,
                                   W.1, a1.1, election.1, globalCGKP.1, j.1, locktb.1, mAC1.1, mAC2.1,
                                   mCA1.1, mCA2.1, signature.1
   )
   ]
  --[ IsIn( ClientId.1, otherB.1 ) ]->
   [
   State_1111111111111111211111111( lock, C.1, ClientId.1, EC.1, P.1,
                                    PkId.1, W.1, a1.1, election.1, globalCGKP.1, j.1, locktb.1, mAC1.1,
                                    mAC2.1, mCA1.1, mCA2.1, otherB.1, signature.1
   )
   ]

// process: lookup ClientId.1 as otherB.1
rule (modulo E) lookupClientIdasotherB_1_111111111111111121111111[color=#408079,
                                                                  no_derivcheck, issapicrule, role='Serv']:
   [
   State_111111111111111121111111( lock, C.1, ClientId.1, EC.1, P.1, PkId.1,
                                   W.1, a1.1, election.1, globalCGKP.1, j.1, locktb.1, mAC1.1, mAC2.1,
                                   mCA1.1, mCA2.1, signature.1
   )
   ]
  --[ IsNotSet( ClientId.1 ) ]->
   [
   State_1111111111111111211111112( lock, C.1, ClientId.1, EC.1, P.1,
                                    PkId.1, W.1, a1.1, election.1, globalCGKP.1, j.1, locktb.1, mAC1.1,
                                    mAC2.1, mCA1.1, mCA2.1, signature.1
   )
   ]

// process: unlock locktb.1;
rule (modulo E) unlocklocktb_0_1111111111111111211111111[color=#408079, issapicrule,
                                                         role='Serv']:
   [
   State_1111111111111111211111111( lock, C.1, ClientId.1, EC.1, P.1,
                                    PkId.1, W.1, a1.1, election.1, globalCGKP.1, j.1, locktb.1, mAC1.1,
                                    mAC2.1, mCA1.1, mCA2.1, otherB.1, signature.1
   )
   ]
  --[ Unlock_0( '0', lock, locktb.1 ), Unlock( '0', lock, locktb.1 ) ]->
   [
   State_11111111111111112111111111( lock, C.1, ClientId.1, EC.1, P.1,
                                     PkId.1, W.1, a1.1, election.1, globalCGKP.1, j.1, locktb.1, mAC1.1,
                                     mAC2.1, mCA1.1, mCA2.1, otherB.1, signature.1
   )
   ]

// process: 0
rule (modulo E) p_0_11111111111111112111111111[color=#408079, issapicrule, role='Serv']:
   [
   State_11111111111111112111111111( lock, C.1, ClientId.1, EC.1, P.1,
                                     PkId.1, W.1, a1.1, election.1, globalCGKP.1, j.1, locktb.1, mAC1.1,
                                     mAC2.1, mCA1.1, mCA2.1, otherB.1, signature.1
   )
   ]
  -->
   [ ]

// process: insert ClientId.1,<C.1, W.1, EC.1, PkId.1, P.1>;
rule (modulo E) insertClientIdCWECPkIdP_0_1111111111111111211111112[color=#408079,
                                                                    issapicrule, role='Serv']:
   [
   State_1111111111111111211111112( lock, C.1, ClientId.1, EC.1, P.1,
                                    PkId.1, W.1, a1.1, election.1, globalCGKP.1, j.1, locktb.1, mAC1.1,
                                    mAC2.1, mCA1.1, mCA2.1, signature.1
   )
   ]
  --[ Insert( ClientId.1, <C.1, W.1, EC.1, PkId.1, P.1> ) ]->
   [
   State_11111111111111112111111121( lock, C.1, ClientId.1, EC.1, P.1,
                                     PkId.1, W.1, a1.1, election.1, globalCGKP.1, j.1, locktb.1, mAC1.1,
                                     mAC2.1, mCA1.1, mCA2.1, signature.1
   )
   ]

// process: event InsertBB( ClientId.1, <C.1, W.1, EC.1, PkId.1, P.1> );
rule (modulo E) eventInsertBBClientIdCWECPkIdP_0_11111111111111112111111121[color=#408079,
                                                                            issapicrule, role='Serv']:
   [
   State_11111111111111112111111121( lock, C.1, ClientId.1, EC.1, P.1,
                                     PkId.1, W.1, a1.1, election.1, globalCGKP.1, j.1, locktb.1, mAC1.1,
                                     mAC2.1, mCA1.1, mCA2.1, signature.1
   )
   ]
  --[ InsertBB( ClientId.1, <C.1, W.1, EC.1, PkId.1, P.1> ) ]->
   [
   State_111111111111111121111111211( lock, C.1, ClientId.1, EC.1, P.1,
                                      PkId.1, W.1, a1.1, election.1, globalCGKP.1, j.1, locktb.1, mAC1.1,
                                      mAC2.1, mCA1.1, mCA2.1, signature.1
   )
   ]

// process: if h(f(sk(globalCGKP.1), W.1))=h(f(sk(globalCGKP.1), w(sk(ClientId.1), v(j.1))))
rule (modulo E) ifhfskglobalCGKPWhfskglobalCGKPwskClientIdvj_0_111111111111111121111111211[color=#408079,
                                                                                           issapicrule,
                                                                                           role='Serv']:
   [
   State_111111111111111121111111211( lock, C.1, ClientId.1, EC.1, P.1,
                                      PkId.1, W.1, a1.1, election.1, globalCGKP.1, j.1, locktb.1, mAC1.1,
                                      mAC2.1, mCA1.1, mCA2.1, signature.1
   )
   ]
  --[
  Pred_Eq( h(f(sk(globalCGKP.1), W.1)),
           h(f(sk(globalCGKP.1), w(sk(ClientId.1), v(j.1))))
  )
  ]->
   [
   State_1111111111111111211111112111( lock, C.1, ClientId.1, EC.1, P.1,
                                       PkId.1, W.1, a1.1, election.1, globalCGKP.1, j.1, locktb.1, mAC1.1,
                                       mAC2.1, mCA1.1, mCA2.1, signature.1
   )
   ]

// process: if h(f(sk(globalCGKP.1), W.1))=h(f(sk(globalCGKP.1), w(sk(ClientId.1), v(j.1))))
rule (modulo E) ifhfskglobalCGKPWhfskglobalCGKPwskClientIdvj_1_111111111111111121111111211[color=#408079,
                                                                                           issapicrule,
                                                                                           role='Serv']:
   [
   State_111111111111111121111111211( lock, C.1, ClientId.1, EC.1, P.1,
                                      PkId.1, W.1, a1.1, election.1, globalCGKP.1, j.1, locktb.1, mAC1.1,
                                      mAC2.1, mCA1.1, mCA2.1, signature.1
   )
   ]
  --[
  Pred_Not_Eq( h(f(sk(globalCGKP.1), W.1)),
               h(f(sk(globalCGKP.1), w(sk(ClientId.1), v(j.1))))
  )
  ]->
   [
   State_1111111111111111211111112112( lock, C.1, ClientId.1, EC.1, P.1,
                                       PkId.1, W.1, a1.1, election.1, globalCGKP.1, j.1, locktb.1, mAC1.1,
                                       mAC2.1, mCA1.1, mCA2.1, signature.1
   )
   ]

// process: out(f(sk(globalCGKP.1), W.1));
rule (modulo E) outfskglobalCGKPW_0_1111111111111111211111112111[color=#408079,
                                                                 issapicrule, role='Serv']:
   [
   State_1111111111111111211111112111( lock, C.1, ClientId.1, EC.1, P.1,
                                       PkId.1, W.1, a1.1, election.1, globalCGKP.1, j.1, locktb.1, mAC1.1,
                                       mAC2.1, mCA1.1, mCA2.1, signature.1
   )
   ]
  -->
   [
   State_11111111111111112111111121111( lock, C.1, ClientId.1, EC.1, P.1,
                                        PkId.1, W.1, a1.1, election.1, globalCGKP.1, j.1, locktb.1, mAC1.1,
                                        mAC2.1, mCA1.1, mCA2.1, signature.1
   ),
   Out( f(sk(globalCGKP.1), W.1) )
   ]

// process: in(CM.1);
rule (modulo E) inCM_0_11111111111111112111111121111[color=#408079, issapicrule, role='Serv']:
   [
   State_11111111111111112111111121111( lock, C.1, ClientId.1, EC.1, P.1,
                                        PkId.1, W.1, a1.1, election.1, globalCGKP.1, j.1, locktb.1, mAC1.1,
                                        mAC2.1, mCA1.1, mCA2.1, signature.1
   ),
   In( CM.1 )
   ]
  -->
   [
   State_111111111111111121111111211111( lock, C.1, CM.1, ClientId.1, EC.1,
                                         P.1, PkId.1, W.1, a1.1, election.1, globalCGKP.1, j.1, locktb.1,
                                         mAC1.1, mAC2.1, mCA1.1, mCA2.1, signature.1
   )
   ]

// process: if verifS(pub(sk(signature.1)), f(sk(globalCGKP.1), CM.1), sign(sk(signature.1), f(sk(globalCGKP.1), w(sk(ClientId.1), cc(ClientId.1)))))=true
rule (modulo E) ifverifSpubsksignaturefskglobalCGKPCMsignsksignaturefskglobalCGKPwskClientIdccClientIdtrue_0_111111111111111121111111211111[color=#408079,
                                                                                                                                            issapicrule,
                                                                                                                                            role='Serv']:
   [
   State_111111111111111121111111211111( lock, C.1, CM.1, ClientId.1, EC.1,
                                         P.1, PkId.1, W.1, a1.1, election.1, globalCGKP.1, j.1, locktb.1,
                                         mAC1.1, mAC2.1, mCA1.1, mCA2.1, signature.1
   )
   ]
  --[
  Pred_Eq( verifS(pub(sk(signature.1)), f(sk(globalCGKP.1), CM.1),
                  sign(sk(signature.1),
                       f(sk(globalCGKP.1), w(sk(ClientId.1), cc(ClientId.1))))),
           true
  )
  ]->
   [
   State_1111111111111111211111112111111( lock, C.1, CM.1, ClientId.1, EC.1,
                                          P.1, PkId.1, W.1, a1.1, election.1, globalCGKP.1, j.1, locktb.1,
                                          mAC1.1, mAC2.1, mCA1.1, mCA2.1, signature.1
   )
   ]

// process: if verifS(pub(sk(signature.1)), f(sk(globalCGKP.1), CM.1), sign(sk(signature.1), f(sk(globalCGKP.1), w(sk(ClientId.1), cc(ClientId.1)))))=true
rule (modulo E) ifverifSpubsksignaturefskglobalCGKPCMsignsksignaturefskglobalCGKPwskClientIdccClientIdtrue_1_111111111111111121111111211111[color=#408079,
                                                                                                                                            issapicrule,
                                                                                                                                            role='Serv']:
   [
   State_111111111111111121111111211111( lock, C.1, CM.1, ClientId.1, EC.1,
                                         P.1, PkId.1, W.1, a1.1, election.1, globalCGKP.1, j.1, locktb.1,
                                         mAC1.1, mAC2.1, mCA1.1, mCA2.1, signature.1
   )
   ]
  --[
  Pred_Not_Eq( verifS(pub(sk(signature.1)), f(sk(globalCGKP.1), CM.1),
                      sign(sk(signature.1),
                           f(sk(globalCGKP.1), w(sk(ClientId.1), cc(ClientId.1))))),
               true
  )
  ]->
   [
   State_1111111111111111211111112111112( lock, C.1, CM.1, ClientId.1, EC.1,
                                          P.1, PkId.1, W.1, a1.1, election.1, globalCGKP.1, j.1, locktb.1,
                                          mAC1.1, mAC2.1, mCA1.1, mCA2.1, signature.1
   )
   ]

// process: event HasVoted( pub(sk(election.1)), sk(globalCGKP.1), sk(signature.1), ClientId.1, <C.1, W.1, EC.1, PkId.1, P.1>, f(sk(globalCGKP.1), CM.1), sign(sk(signature.1), f(sk(globalCGKP.1), w(sk(ClientId.1), cc(ClientId.1)))) );
rule (modulo E) eventHasVotedpubskelectionskglobalCGKPsksignatureClientIdCWECPkIdPfskglobalCGKPCMsignsksignaturefskglobalCGKPwskClientIdccClientId_0_1111111111111111211111112111111[color=#408079,
                                                                                                                                                                                     issapicrule,
                                                                                                                                                                                     role='Serv']:
   [
   State_1111111111111111211111112111111( lock, C.1, CM.1, ClientId.1, EC.1,
                                          P.1, PkId.1, W.1, a1.1, election.1, globalCGKP.1, j.1, locktb.1,
                                          mAC1.1, mAC2.1, mCA1.1, mCA2.1, signature.1
   )
   ]
  --[
  HasVoted( pub(sk(election.1)), sk(globalCGKP.1), sk(signature.1),
            ClientId.1, <C.1, W.1, EC.1, PkId.1, P.1>, f(sk(globalCGKP.1), CM.1),
            sign(sk(signature.1),
                 f(sk(globalCGKP.1), w(sk(ClientId.1), cc(ClientId.1))))
  )
  ]->
   [
   State_11111111111111112111111121111111( lock, C.1, CM.1, ClientId.1,
                                           EC.1, P.1, PkId.1, W.1, a1.1, election.1, globalCGKP.1, j.1,
                                           locktb.1, mAC1.1, mAC2.1, mCA1.1, mCA2.1, signature.1
   )
   ]

// process: out(f(sk(globalCGKP.1), CM.1));
rule (modulo E) outfskglobalCGKPCM_0_11111111111111112111111121111111[color=#408079,
                                                                      issapicrule, role='Serv']:
   [
   State_11111111111111112111111121111111( lock, C.1, CM.1, ClientId.1,
                                           EC.1, P.1, PkId.1, W.1, a1.1, election.1, globalCGKP.1, j.1,
                                           locktb.1, mAC1.1, mAC2.1, mCA1.1, mCA2.1, signature.1
   )
   ]
  -->
   [
   State_111111111111111121111111211111111( lock, C.1, CM.1, ClientId.1,
                                            EC.1, P.1, PkId.1, W.1, a1.1, election.1, globalCGKP.1, j.1,
                                            locktb.1, mAC1.1, mAC2.1, mCA1.1, mCA2.1, signature.1
   ),
   Out( f(sk(globalCGKP.1), CM.1) )
   ]

// process: unlock locktb.1;
rule (modulo E) unlocklocktb_0_111111111111111121111111211111111[color=#408079, issapicrule,
                                                                 role='Serv']:
   [
   State_111111111111111121111111211111111( lock, C.1, CM.1, ClientId.1,
                                            EC.1, P.1, PkId.1, W.1, a1.1, election.1, globalCGKP.1, j.1,
                                            locktb.1, mAC1.1, mAC2.1, mCA1.1, mCA2.1, signature.1
   )
   ]
  --[ Unlock_0( '0', lock, locktb.1 ), Unlock( '0', lock, locktb.1 ) ]->
   [
   State_1111111111111111211111112111111111( lock, C.1, CM.1, ClientId.1,
                                             EC.1, P.1, PkId.1, W.1, a1.1, election.1, globalCGKP.1, j.1,
                                             locktb.1, mAC1.1, mAC2.1, mCA1.1, mCA2.1, signature.1
   )
   ]

// process: 0
rule (modulo E) p_0_1111111111111111211111112111111111[color=#408079, issapicrule, role='Serv']:
   [
   State_1111111111111111211111112111111111( lock, C.1, CM.1, ClientId.1,
                                             EC.1, P.1, PkId.1, W.1, a1.1, election.1, globalCGKP.1, j.1,
                                             locktb.1, mAC1.1, mAC2.1, mCA1.1, mCA2.1, signature.1
   )
   ]
  -->
   [ ]

// process: unlock locktb.1;
rule (modulo E) unlocklocktb_0_1111111111111111211111112111112[color=#408079, issapicrule,
                                                               role='Serv']:
   [
   State_1111111111111111211111112111112( lock, C.1, CM.1, ClientId.1, EC.1,
                                          P.1, PkId.1, W.1, a1.1, election.1, globalCGKP.1, j.1, locktb.1,
                                          mAC1.1, mAC2.1, mCA1.1, mCA2.1, signature.1
   )
   ]
  --[ Unlock_0( '0', lock, locktb.1 ), Unlock( '0', lock, locktb.1 ) ]->
   [
   State_11111111111111112111111121111121( lock, C.1, CM.1, ClientId.1,
                                           EC.1, P.1, PkId.1, W.1, a1.1, election.1, globalCGKP.1, j.1,
                                           locktb.1, mAC1.1, mAC2.1, mCA1.1, mCA2.1, signature.1
   )
   ]

// process: 0
rule (modulo E) p_0_11111111111111112111111121111121[color=#408079, issapicrule, role='Serv']:
   [
   State_11111111111111112111111121111121( lock, C.1, CM.1, ClientId.1,
                                           EC.1, P.1, PkId.1, W.1, a1.1, election.1, globalCGKP.1, j.1,
                                           locktb.1, mAC1.1, mAC2.1, mCA1.1, mCA2.1, signature.1
   )
   ]
  -->
   [ ]

// process: unlock locktb.1;
rule (modulo E) unlocklocktb_0_1111111111111111211111112112[color=#408079, issapicrule,
                                                            role='Serv']:
   [
   State_1111111111111111211111112112( lock, C.1, ClientId.1, EC.1, P.1,
                                       PkId.1, W.1, a1.1, election.1, globalCGKP.1, j.1, locktb.1, mAC1.1,
                                       mAC2.1, mCA1.1, mCA2.1, signature.1
   )
   ]
  --[ Unlock_0( '0', lock, locktb.1 ), Unlock( '0', lock, locktb.1 ) ]->
   [
   State_11111111111111112111111121121( lock, C.1, ClientId.1, EC.1, P.1,
                                        PkId.1, W.1, a1.1, election.1, globalCGKP.1, j.1, locktb.1, mAC1.1,
                                        mAC2.1, mCA1.1, mCA2.1, signature.1
   )
   ]

// process: 0
rule (modulo E) p_0_11111111111111112111111121121[color=#408079, issapicrule, role='Serv']:
   [
   State_11111111111111112111111121121( lock, C.1, ClientId.1, EC.1, P.1,
                                        PkId.1, W.1, a1.1, election.1, globalCGKP.1, j.1, locktb.1, mAC1.1,
                                        mAC2.1, mCA1.1, mCA2.1, signature.1
   )
   ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_11111111111111112111112[color=#408079,
                                            issapicrule, role='Serv']:
   [
   State_11111111111111112111112( C.1, ClientId.1, EC.1, P.1, PkId.1, W.1,
                                  a1.1, election.1, globalCGKP.1, j.1, locktb.1, mAC1.1, mAC2.1, mCA1.1,
                                  mCA2.1, signature.1
   )
   ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_1111111111111111211112[color=#408079,
                                           issapicrule, role='Serv']:
   [
   State_1111111111111111211112( C.1, ClientId.1, EC.1, P.1, PkId.1, W.1,
                                 a1.1, election.1, globalCGKP.1, j.1, locktb.1, mAC1.1, mAC2.1, mCA1.1,
                                 mCA2.1, signature.1
   )
   ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_111111111111111121112[color=#408079,
                                          issapicrule, role='Serv']:
   [
   State_111111111111111121112( C.1, ClientId.1, EC.1, P.1, PkId.1, W.1,
                                a1.1, election.1, globalCGKP.1, j.1, locktb.1, mAC1.1, mAC2.1, mCA1.1,
                                mCA2.1, signature.1
   )
   ]
  -->
   [ ]

restriction set_in:
  "∀ x y #t3.
    (IsIn( x, y ) @ #t3) ⇒
    (∃ #t2.
      ((Insert( x, y ) @ #t2) ∧ (#t2 < #t3)) ∧
      (∀ #t1 yp.
        (Insert( x, yp ) @ #t1) ⇒ (((#t1 < #t2) ∨ (#t1 = #t2)) ∨ (#t3 < #t1))))"

restriction set_notin:
  "∀ x #t3.
    (IsNotSet( x ) @ #t3) ⇒ (∀ #t1 y. (Insert( x, y ) @ #t1) ⇒ (#t3 < #t1))"
  // safety formula

restriction predicate_eq:
  "∀ #i a b. (Pred_Eq( a, b ) @ #i) ⇒ (a = b)"
  // safety formula

restriction predicate_not_eq:
  "∀ #i a b. (Pred_Not_Eq( a, b ) @ #i) ⇒ (¬(a = b))"
  // safety formula

restriction single_session:
  "∀ #i #j. ((Init( ) @ #i) ∧ (Init( ) @ #j)) ⇒ (#i = #j)"
  // safety formula

restriction locking_0:
  "∀ p pp l x lp #t1 #t3.
    ((Lock_0( p, l, x ) @ #t1) ∧ (Lock( pp, lp, x ) @ #t3)) ⇒
    ((((#t1 < #t3) ∧
       (∃ #t2.
         (((((Unlock_0( p, l, x ) @ #t2) ∧ (#t1 < #t2)) ∧ (#t2 < #t3)) ∧
           (∀ #t0 pp.1. (Unlock( pp.1, l, x ) @ #t0) ⇒ (#t0 = #t2))) ∧
          (∀ pp.1 lpp #t0.
            (Lock( pp.1, lpp, x ) @ #t0) ⇒
            (((#t0 < #t1) ∨ (#t0 = #t1)) ∨ (#t2 < #t0)))) ∧
         (∀ pp.1 lpp #t0.
           (Unlock( pp.1, lpp, x ) @ #t0) ⇒
           (((#t0 < #t1) ∨ (#t2 < #t0)) ∨ (#t2 = #t0))))) ∨
      (#t3 < #t1)) ∨
     (#t1 = #t3))"

/*
WARNING: the following wellformedness checks failed!

Subterm Convergence Warning
===========================

  User-defined equations must be convergent and have the finite variant property. The following equations are not subterm convergent. If you are sure that the set of equations is nevertheless convergent and has the finite variant property, you can ignore this warning and continue 

    pk(id) = pub(sk(id))
   
 For more information, please refer to the manual : https://tamarin-prover.com/manual/master/book/010_modeling-issues.html 
*/


end
#end_spthy

#tamarin_dylean Scytl_Voting_System.deep as Scytl_Voting_System.Replay
