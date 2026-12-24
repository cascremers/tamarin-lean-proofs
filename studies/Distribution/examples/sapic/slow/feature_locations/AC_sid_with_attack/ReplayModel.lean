-- The theory of `examples/sapic/slow/feature-locations/AC_sid_with_attack.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `AC_sid_with_attack.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory AC_sid

begin

// Function signature and definition of the equational theory E

functions: check_rep/2 [destructor], fst/1, get_rep/1 [destructor],
           list/2, pair/2, prog/3, rep/2 [private], report/1, snd/1
equations:
    check_rep(rep(x.1, x.2), x.2) = x.1,
    fst(<x.1, x.2>) = x.1,
    get_rep(rep(x.1, x.2)) = x.1,
    snd(<x.1, x.2>) = x.2

heuristic: p

predicate: Report( x, y )<=>¬(y = 'l')

lemma attested_comput:
  exists-trace
  "¬(∀ #t1 h.
      (Voutput( h ) @ #t1) ⇒ (∃ #t2. (Poutput( h ) @ #t2) ∧ (#t2 < #t1)))"
/*
guarded formula characterizing all satisfying traces:
"∃ #t1 h.
  (Voutput( h ) @ #t1) ∧ ∀ #t2. (Poutput( h ) @ #t2) ⇒ ¬(#t2 < #t1)"
*/
by sorry

restriction Restr_ReportRule_1:
  "∀ x #NOW. (Restr_ReportRule_1( x ) @ #NOW) ⇒ (¬(x = 'l'))"
  // safety formula

// process: new init.1;
rule (modulo E) ReportRule[color=#ffffff,
                           issapicrule, role='Process']:
   [ In( <x, loc> ) ]
  --[ Restr_ReportRule_1( loc ) ]->
   [ Out( rep(x, loc) ) ]

// process: new init.1;
rule (modulo E) Init[color=#ffffff, issapicrule,
                     role='Process']:
   [ ] --[ Init( ) ]-> [ State_( ) ]

// process: new init.1;
rule (modulo E) newinit_0_[color=#ffffff,
                           issapicrule, role='Process']:
   [ State_( ), Fr( init.1 ) ] --> [ State_1( init.1 ) ]

// process: !
rule (modulo E) p_0_1[color=#ffffff, issapicrule,
                      role='Process']:
   [ State_1( init.1 ) ] --> [ !Semistate_11( init.1 ) ]

// process: !
rule (modulo E) p_1_1[color=#ffffff, issapicrule,
                      role='Process']:
   [ !Semistate_11( init.1 ) ] --> [ State_11( init.1 ) ]

// process: |
rule (modulo E) p_0_11[color=#ffffff, issapicrule,
                       role='Process']:
   [ State_11( init.1 ) ] --> [ State_111( init.1 ), State_112( init.1 ) ]

// process: new state.1;
rule (modulo E) newstate_0_111[color=#ffffff,
                               issapicrule, role='Process']:
   [ State_111( init.1 ), Fr( state.1 ) ]
  -->
   [ State_1111( init.1, state.1 ) ]

// process: insert state.1,init.1;
rule (modulo E) insertstateinit_0_1111[color=#ffffff, issapicrule, role='Process']:
   [ State_1111( init.1, state.1 ) ]
  --[ Insert( state.1, init.1 ) ]->
   [ State_11111( init.1, state.1 ) ]

// process: !
rule (modulo E) p_0_11111[color=#ffffff, issapicrule,
                          role='Process']:
   [ State_11111( init.1, state.1 ) ]
  -->
   [ !Semistate_111111( init.1, state.1 ) ]

// process: !
rule (modulo E) p_1_11111[color=#ffffff, issapicrule,
                          role='Process']:
   [ !Semistate_111111( init.1, state.1 ) ]
  -->
   [ State_111111( init.1, state.1 ) ]

// process: r();
rule (modulo E) r_0_111111[color=#ffffff, issapicrule,
                           role='Process']:
   [ State_111111( init.1, state.1 ) ]
  -->
   [ State_1111111( init.1, state.1 ) ]

// process: new sid.1;
rule (modulo E) newsid_0_1111111[color=#405280,
                                 issapicrule, role='r']:
   [ State_1111111( init.1, state.1 ), Fr( sid.1 ) ]
  -->
   [ State_11111111( init.1, sid.1, state.1 ) ]

// process: out(<sid.1, rep(sid.1, 'l')>);
rule (modulo E) outsidrepsidl_0_11111111[color=#405280, issapicrule, role='r']:
   [ State_11111111( init.1, sid.1, state.1 ) ]
  -->
   [
   State_111111111( init.1, sid.1, state.1 ),
   Out( <sid.1, rep(sid.1, 'l')> )
   ]

// process: !
rule (modulo E) p_0_111111111[color=#405280, issapicrule,
                              role='r']:
   [ State_111111111( init.1, sid.1, state.1 ) ]
  -->
   [ !Semistate_1111111111( init.1, sid.1, state.1 ) ]

// process: !
rule (modulo E) p_1_111111111[color=#405280, issapicrule,
                              role='r']:
   [ !Semistate_1111111111( init.1, sid.1, state.1 ) ]
  -->
   [ State_1111111111( init.1, sid.1, state.1 ) ]

// process: lock state.1;
rule (modulo E) lockstate_0_1111111111[color=#405280, issapicrule, role='r']:
   [ State_1111111111( init.1, sid.1, state.1 ), Fr( lock ) ]
  --[ Lock_0( '0', lock, state.1 ), Lock( '0', lock, state.1 ) ]->
   [ State_11111111111( lock, init.1, sid.1, state.1 ) ]

// process: lookup state.1 as ipo.1
rule (modulo E) lookupstateasipo_0_11111111111[color=#405280, no_derivcheck, issapicrule,
                                               role='r']:
   [ State_11111111111( lock, init.1, sid.1, state.1 ) ]
  --[ IsIn( state.1, ipo.1 ) ]->
   [ State_111111111111( lock, init.1, ipo.1, sid.1, state.1 ) ]

// process: lookup state.1 as ipo.1
rule (modulo E) lookupstateasipo_1_11111111111[color=#405280, no_derivcheck, issapicrule,
                                               role='r']:
   [ State_11111111111( lock, init.1, sid.1, state.1 ) ]
  --[ IsNotSet( state.1 ) ]->
   [ State_111111111112( lock, init.1, sid.1, state.1 ) ]

// process: in(ip.1);
rule (modulo E) inip_0_111111111111[color=#405280,
                                    issapicrule, role='r']:
   [ State_111111111111( lock, init.1, ipo.1, sid.1, state.1 ), In( ip.1 ) ]
  -->
   [ State_1111111111111( lock, init.1, ip.1, ipo.1, sid.1, state.1 ) ]

// process: new r.1;
rule (modulo E) newr_0_1111111111111[color=#405280,
                                     issapicrule, role='r']:
   [
   State_1111111111111( lock, init.1, ip.1, ipo.1, sid.1, state.1 ),
   Fr( r.1 )
   ]
  -->
   [ State_11111111111111( lock, init.1, ip.1, ipo.1, r.1, sid.1, state.1 )
   ]

// process: event Poutput( <prog(r.1, ip.1, ipo.1), ip.1, ipo.1> );
rule (modulo E) eventPoutputprogripipoipipo_0_11111111111111[color=#405280,
                                                             issapicrule, role='r']:
   [ State_11111111111111( lock, init.1, ip.1, ipo.1, r.1, sid.1, state.1 )
   ]
  --[ Poutput( <prog(r.1, ip.1, ipo.1), ip.1, ipo.1> ) ]->
   [ State_111111111111111( lock, init.1, ip.1, ipo.1, r.1, sid.1, state.1 )
   ]

// process: out(<prog(r.1, ip.1, ipo.1), rep(<prog(r.1, ip.1, ipo.1), ip.1, sid.1>, 'l')>);
rule (modulo E) outprogripiporepprogripipoipsidl_0_111111111111111[color=#405280,
                                                                   issapicrule, role='r']:
   [ State_111111111111111( lock, init.1, ip.1, ipo.1, r.1, sid.1, state.1 )
   ]
  -->
   [
   State_1111111111111111( lock, init.1, ip.1, ipo.1, r.1, sid.1, state.1 ),
   Out( <prog(r.1, ip.1, ipo.1), 
         rep(<prog(r.1, ip.1, ipo.1), ip.1, sid.1>, 'l')>
   )
   ]

// process: insert state.1,<prog(r.1, ip.1, ipo.1), list(ip.1, ipo.1)>;
rule (modulo E) insertstateprogripipolistipipo_0_1111111111111111[color=#405280,
                                                                  issapicrule, role='r']:
   [
   State_1111111111111111( lock, init.1, ip.1, ipo.1, r.1, sid.1, state.1 )
   ]
  --[ Insert( state.1, <prog(r.1, ip.1, ipo.1), list(ip.1, ipo.1)> ) ]->
   [
   State_11111111111111111( lock, init.1, ip.1, ipo.1, r.1, sid.1, state.1 )
   ]

// process: unlock state.1;
rule (modulo E) unlockstate_0_11111111111111111[color=#405280, issapicrule, role='r']:
   [
   State_11111111111111111( lock, init.1, ip.1, ipo.1, r.1, sid.1, state.1 )
   ]
  --[ Unlock_0( '0', lock, state.1 ), Unlock( '0', lock, state.1 ) ]->
   [
   State_111111111111111111( lock, init.1, ip.1, ipo.1, r.1, sid.1, state.1
   )
   ]

// process: 0
rule (modulo E) p_0_111111111111111111[color=#405280,
                                       issapicrule, role='r']:
   [
   State_111111111111111111( lock, init.1, ip.1, ipo.1, r.1, sid.1, state.1
   )
   ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_111111111112[color=#405280, issapicrule,
                                 role='r']:
   [ State_111111111112( lock, init.1, sid.1, state.1 ) ] --> [ ]

// process: !
rule (modulo E) p_0_112[color=#ffffff, issapicrule,
                        role='Process']:
   [ State_112( init.1 ) ] --> [ !Semistate_1121( init.1 ) ]

// process: !
rule (modulo E) p_1_112[color=#ffffff, issapicrule,
                        role='Process']:
   [ !Semistate_1121( init.1 ) ] --> [ State_1121( init.1 ) ]

// process: new state.2;
rule (modulo E) newstate_0_1121[color=#ffffff,
                                issapicrule, role='Process']:
   [ State_1121( init.1 ), Fr( state.2 ) ]
  -->
   [ State_11211( init.1, state.2 ) ]

// process: insert state.2,init.1;
rule (modulo E) insertstateinit_0_11211[color=#ffffff, issapicrule, role='Process']:
   [ State_11211( init.1, state.2 ) ]
  --[ Insert( state.2, init.1 ) ]->
   [ State_112111( init.1, state.2 ) ]

// process: !
rule (modulo E) p_0_112111[color=#ffffff, issapicrule,
                           role='Process']:
   [ State_112111( init.1, state.2 ) ]
  -->
   [ !Semistate_1121111( init.1, state.2 ) ]

// process: !
rule (modulo E) p_1_112111[color=#ffffff, issapicrule,
                           role='Process']:
   [ !Semistate_1121111( init.1, state.2 ) ]
  -->
   [ State_1121111( init.1, state.2 ) ]

// process: v();
rule (modulo E) v_0_1121111[color=#ffffff, issapicrule,
                            role='Process']:
   [ State_1121111( init.1, state.2 ) ]
  -->
   [ State_11211111( init.1, state.2 ) ]

// process: in(<sid.2, r_sid.2>);
rule (modulo E) insidrsid_0_11211111[color=#658040, issapicrule, role='v']:
   [ State_11211111( init.1, state.2 ), In( <sid.2, r_sid.2> ) ]
  -->
   [ State_112111111( init.1, r_sid.2, sid.2, state.2 ) ]

// process: if sid.2=check_rep(r_sid.2, 'l')
rule (modulo E) ifsidcheckreprsidl_0_112111111[color=#658040, issapicrule,
                                               role='v']:
   [ State_112111111( init.1, r_sid.2, sid.2, state.2 ) ]
  --[ Pred_Eq( sid.2, check_rep(r_sid.2, 'l') ) ]->
   [ State_1121111111( init.1, r_sid.2, sid.2, state.2 ) ]

// process: if sid.2=check_rep(r_sid.2, 'l')
rule (modulo E) ifsidcheckreprsidl_1_112111111[color=#658040, issapicrule,
                                               role='v']:
   [ State_112111111( init.1, r_sid.2, sid.2, state.2 ) ]
  --[ Pred_Not_Eq( sid.2, check_rep(r_sid.2, 'l') ) ]->
   [ State_1121111112( init.1, r_sid.2, sid.2, state.2 ) ]

// process: !
rule (modulo E) p_0_1121111111[color=#658040, issapicrule,
                               role='v']:
   [ State_1121111111( init.1, r_sid.2, sid.2, state.2 ) ]
  -->
   [ !Semistate_11211111111( init.1, r_sid.2, sid.2, state.2 ) ]

// process: !
rule (modulo E) p_1_1121111111[color=#658040, issapicrule,
                               role='v']:
   [ !Semistate_11211111111( init.1, r_sid.2, sid.2, state.2 ) ]
  -->
   [ State_11211111111( init.1, r_sid.2, sid.2, state.2 ) ]

// process: lock state.2;
rule (modulo E) lockstate_0_11211111111[color=#658040, issapicrule, role='v']:
   [ State_11211111111( init.1, r_sid.2, sid.2, state.2 ), Fr( lock.1 ) ]
  --[ Lock_1( '1', lock.1, state.2 ), Lock( '1', lock.1, state.2 ) ]->
   [ State_112111111111( init.1, lock.1, r_sid.2, sid.2, state.2 ) ]

// process: lookup state.2 as ipo.2
rule (modulo E) lookupstateasipo_0_112111111111[color=#658040, no_derivcheck, issapicrule,
                                                role='v']:
   [ State_112111111111( init.1, lock.1, r_sid.2, sid.2, state.2 ) ]
  --[ IsIn( state.2, ipo.2 ) ]->
   [ State_1121111111111( init.1, lock.1, ipo.2, r_sid.2, sid.2, state.2 ) ]

// process: lookup state.2 as ipo.2
rule (modulo E) lookupstateasipo_1_112111111111[color=#658040, no_derivcheck, issapicrule,
                                                role='v']:
   [ State_112111111111( init.1, lock.1, r_sid.2, sid.2, state.2 ) ]
  --[ IsNotSet( state.2 ) ]->
   [ State_1121111111112( init.1, lock.1, r_sid.2, sid.2, state.2 ) ]

// process: in(ip.2);
rule (modulo E) inip_0_1121111111111[color=#658040,
                                     issapicrule, role='v']:
   [
   State_1121111111111( init.1, lock.1, ipo.2, r_sid.2, sid.2, state.2 ),
   In( ip.2 )
   ]
  -->
   [
   State_11211111111111( init.1, lock.1, ip.2, ipo.2, r_sid.2, sid.2,
                         state.2
   )
   ]

// process: in(<o.2, signedios.1>);
rule (modulo E) inosignedios_0_11211111111111[color=#658040, issapicrule, role='v']:
   [
   State_11211111111111( init.1, lock.1, ip.2, ipo.2, r_sid.2, sid.2,
                         state.2
   ),
   In( <o.2, signedios.1> )
   ]
  -->
   [
   State_112111111111111( init.1, lock.1, signedios.1, ip.2, ipo.2, o.2,
                          r_sid.2, sid.2, state.2
   )
   ]

// process: if <o.2, ip.2, sid.2>=check_rep(signedios.1, 'l')
rule (modulo E) ifoipsidcheckrepsignediosl_0_112111111111111[color=#658040,
                                                             issapicrule, role='v']:
   [
   State_112111111111111( init.1, lock.1, signedios.1, ip.2, ipo.2, o.2,
                          r_sid.2, sid.2, state.2
   )
   ]
  --[ Pred_Eq( <o.2, ip.2, sid.2>, check_rep(signedios.1, 'l') ) ]->
   [
   State_1121111111111111( init.1, lock.1, signedios.1, ip.2, ipo.2, o.2,
                           r_sid.2, sid.2, state.2
   )
   ]

// process: if <o.2, ip.2, sid.2>=check_rep(signedios.1, 'l')
rule (modulo E) ifoipsidcheckrepsignediosl_1_112111111111111[color=#658040,
                                                             issapicrule, role='v']:
   [
   State_112111111111111( init.1, lock.1, signedios.1, ip.2, ipo.2, o.2,
                          r_sid.2, sid.2, state.2
   )
   ]
  --[ Pred_Not_Eq( <o.2, ip.2, sid.2>, check_rep(signedios.1, 'l') ) ]->
   [
   State_1121111111111112( init.1, lock.1, signedios.1, ip.2, ipo.2, o.2,
                           r_sid.2, sid.2, state.2
   )
   ]

// process: event Voutput( <o.2, ip.2, ipo.2> );
rule (modulo E) eventVoutputoipipo_0_1121111111111111[color=#658040,
                                                      issapicrule, role='v']:
   [
   State_1121111111111111( init.1, lock.1, signedios.1, ip.2, ipo.2, o.2,
                           r_sid.2, sid.2, state.2
   )
   ]
  --[ Voutput( <o.2, ip.2, ipo.2> ) ]->
   [
   State_11211111111111111( init.1, lock.1, signedios.1, ip.2, ipo.2, o.2,
                            r_sid.2, sid.2, state.2
   )
   ]

// process: insert state.2,<o.2, list(ip.2, ipo.2)>;
rule (modulo E) insertstateolistipipo_0_11211111111111111[color=#658040,
                                                          issapicrule, role='v']:
   [
   State_11211111111111111( init.1, lock.1, signedios.1, ip.2, ipo.2, o.2,
                            r_sid.2, sid.2, state.2
   )
   ]
  --[ Insert( state.2, <o.2, list(ip.2, ipo.2)> ) ]->
   [
   State_112111111111111111( init.1, lock.1, signedios.1, ip.2, ipo.2, o.2,
                             r_sid.2, sid.2, state.2
   )
   ]

// process: unlock state.2;
rule (modulo E) unlockstate_0_112111111111111111[color=#658040, issapicrule, role='v']:
   [
   State_112111111111111111( init.1, lock.1, signedios.1, ip.2, ipo.2, o.2,
                             r_sid.2, sid.2, state.2
   )
   ]
  --[ Unlock_1( '1', lock.1, state.2 ), Unlock( '1', lock.1, state.2 ) ]->
   [
   State_1121111111111111111( init.1, lock.1, signedios.1, ip.2, ipo.2, o.2,
                              r_sid.2, sid.2, state.2
   )
   ]

// process: 0
rule (modulo E) p_0_1121111111111111111[color=#658040,
                                        issapicrule, role='v']:
   [
   State_1121111111111111111( init.1, lock.1, signedios.1, ip.2, ipo.2, o.2,
                              r_sid.2, sid.2, state.2
   )
   ]
  -->
   [ ]

// process: event Fail( );
rule (modulo E) eventFail_0_1121111111111112[color=#658040, issapicrule, role='v']:
   [
   State_1121111111111112( init.1, lock.1, signedios.1, ip.2, ipo.2, o.2,
                           r_sid.2, sid.2, state.2
   )
   ]
  --[ Fail( ) ]->
   [
   State_11211111111111121( init.1, lock.1, signedios.1, ip.2, ipo.2, o.2,
                            r_sid.2, sid.2, state.2
   )
   ]

// process: unlock state.2;
rule (modulo E) unlockstate_0_11211111111111121[color=#658040, issapicrule, role='v']:
   [
   State_11211111111111121( init.1, lock.1, signedios.1, ip.2, ipo.2, o.2,
                            r_sid.2, sid.2, state.2
   )
   ]
  --[ Unlock_1( '1', lock.1, state.2 ), Unlock( '1', lock.1, state.2 ) ]->
   [
   State_112111111111111211( init.1, lock.1, signedios.1, ip.2, ipo.2, o.2,
                             r_sid.2, sid.2, state.2
   )
   ]

// process: 0
rule (modulo E) p_0_112111111111111211[color=#658040,
                                       issapicrule, role='v']:
   [
   State_112111111111111211( init.1, lock.1, signedios.1, ip.2, ipo.2, o.2,
                             r_sid.2, sid.2, state.2
   )
   ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_1121111111112[color=#658040,
                                  issapicrule, role='v']:
   [ State_1121111111112( init.1, lock.1, r_sid.2, sid.2, state.2 ) ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_1121111112[color=#658040, issapicrule,
                               role='v']:
   [ State_1121111112( init.1, r_sid.2, sid.2, state.2 ) ] --> [ ]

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

restriction locking_1:
  "∀ p pp l x lp #t1 #t3.
    ((Lock_1( p, l, x ) @ #t1) ∧ (Lock( pp, lp, x ) @ #t3)) ⇒
    ((((#t1 < #t3) ∧
       (∃ #t2.
         (((((Unlock_1( p, l, x ) @ #t2) ∧ (#t1 < #t2)) ∧ (#t2 < #t3)) ∧
           (∀ #t0 pp.1. (Unlock( pp.1, l, x ) @ #t0) ⇒ (#t0 = #t2))) ∧
          (∀ pp.1 lpp #t0.
            (Lock( pp.1, lpp, x ) @ #t0) ⇒
            (((#t0 < #t1) ∨ (#t0 = #t1)) ∨ (#t2 < #t0)))) ∧
         (∀ pp.1 lpp #t0.
           (Unlock( pp.1, lpp, x ) @ #t0) ⇒
           (((#t0 < #t1) ∨ (#t2 < #t0)) ∨ (#t2 = #t0))))) ∨
      (#t3 < #t1)) ∨
     (#t1 = #t3))"

/* All wellformedness checks were successful. */


end
#end_spthy

#tamarin_dylean AC_sid.deep as AC_sid.Replay
