/- The spthy file from `pkcs11-templates.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.DyLeanProof

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory PKCS11TemplatePolicy

begin

// Function signature and definition of the equational theory E

functions: attdec/1, attenc/1, attextr/1, attsens/1, atttrus/1,
           attunwrap/1, attut/1, attwrap/1, attwt/1, attwwt/1, fst/1, key/1, pair/2,
           sdec/2, senc/2, snd/1, tem/1
equations:
    attdec(<wrap, unwrap, enc, dec, sens, extr, trus, wwt, wt, ut>) = dec,
    attenc(<wrap, unwrap, enc, dec, sens, extr, trus, wwt, wt, ut>) = enc,
    attextr(<wrap, unwrap, enc, dec, sens, extr, trus, wwt, wt, ut>) = extr,
    attsens(<wrap, unwrap, enc, dec, sens, extr, trus, wwt, wt, ut>) = sens,
    atttrus(<wrap, unwrap, enc, dec, sens, extr, trus, wwt, wt, ut>) = trus,
    attunwrap(<wrap, unwrap, enc, dec, sens, extr, trus, wwt, wt, ut>)
  = unwrap,
    attut(<wrap, unwrap, enc, dec, sens, extr, trus, wwt, wt, ut>) = ut,
    attwrap(<wrap, unwrap, enc, dec, sens, extr, trus, wwt, wt, ut>) = wrap,
    attwt(<wrap, unwrap, enc, dec, sens, extr, trus, wwt, wt, ut>) = wt,
    attwwt(<wrap, unwrap, enc, dec, sens, extr, trus, wwt, wt, ut>) = wwt,
    fst(<x.1, x.2>) = x.1,
    key(<k, templ>) = k,
    sdec(senc(x.1, x.2), x.2) = x.1,
    snd(<x.1, x.2>) = x.2,
    tem(<k, templ>) = templ

heuristic: p

predicate: Can_encrypt( wrap, unwrap, enc, dec, sens, extr, trus, wwt, wt, ut
)<=>enc = 'on'

predicate: Can_decrypt( wrap, unwrap, enc, dec, sens, extr, trus, wwt, wt, ut
)<=>dec = 'on'

predicate: Can_wrap( wrap1, unwrap1, enc1, dec1, sens1, extr1, trus1, wwt1,
          wt1, ut1, wrap2, unwrap2, enc2, dec2, sens2, extr2, trus2, wwt2,
          wt2, ut2
)<=>((wrap1 = 'on') ∧ (extr2 = 'on')) ∧
((wwt2 = 'off') ∨ ((wwt2 = 'on') ∧ (trus1 = 'on')))

predicate: Can_unwrap( wrap, unwrap, enc, dec, sens, extr, trus, wwt, wt, ut )<=>unwrap = 'on'

predicate: Can_get_keyvalue( wrap, unwrap, enc, dec, sens, extr, trus, wwt,
                  wt, ut
)<=>sens = 'off'

predicate: Permits( t_wrap, t_unwrap, t_enc, t_dec, t_sens, t_extr, t_trus,
         t_wwt, t_wt, t_ut, wrap, unwrap, enc, dec, sens, extr, trus, wwt,
         wt, ut
)<=>(((((((((t_wrap = wrap) ∧ (t_unwrap = unwrap)) ∧ (t_enc = enc)) ∧
      (t_dec = dec)) ∧
     (t_sens = sens)) ∧
    (t_extr = extr)) ∧
   (t_trus = trus)) ∧
  (t_wwt = wwt)) ∧
 (t_wt = wt)) ∧
(t_ut = ut)

lemma dec_limits [use_induction, reuse]:
  all-traces
  "(((((∀ k m #t1.
         (DecUsing( k, m ) @ #t1) ⇒
         (((((∃ h2 k2 #t2 #t3.
               (((NewKey( h2, k2, 'on' ) @ #t2) ∧ (!KU( k2 ) @ #t3)) ∧ (#t2 < #t1)) ∧
               (#t3 < #t1)) ∨
             (∃ h2 #t2 #t3 #t4.
               (((((NewKey( h2, k, 'off' ) @ #t2) ∧ (!KU( k ) @ #t3)) ∧
                  (!KU( m ) @ #t4)) ∧
                 (#t2 < #t1)) ∧
                (#t3 < #t1)) ∧
               (#t4 < #t1))) ∨
            (∃ #t2. (EncUsing( k, m ) @ #t2) ∧ (#t2 < #t1))) ∨
           (∃ h2 k2 #t2 #t3 a.
             (((Unwrapped( h2, k2, a ) @ #t2) ∧ (!KU( k2 ) @ #t3)) ∧ (#t2 < #t1)) ∧
             (#t3 < #t1))) ∨
          (∃ #t2 #t3 h1 h2 k2.
            (((WrapKey( h2, k2, 'on' ) @ #t2) ∧ (DecKey( h1, k2, 'on' ) @ #t3)) ∧
             (#t2 < #t1)) ∧
            (#t3 < #t1)))) ∧
       (∀ k #t2.
         (GetKeyValue( k ) @ #t2) ⇒ (∃ L_h #t1. NewKey( L_h, k, 'off' ) @ #t1))) ∧
      (¬(∃ L_h k wrap unwrap enc dec sens extr trus wwt wt #t.
          Insert( <'obj', L_h>,
                  <k, wrap, unwrap, enc, dec, sens, extr, trus, wwt, wt, 'trusted'>
          ) @ #t))) ∧
     (¬(∃ L_h k wrap unwrap enc dec sens extr trus wwt wt #t.
         Insert( <'obj', L_h>,
                 <k, wrap, unwrap, enc, dec, sens, extr, trus, wwt, wt, 'untrusted'>
         ) @ #t))) ∧
    (¬(∃ L_h k wrap unwrap enc dec sens extr trus wwt ut #t.
        Insert( <'obj', L_h>,
                <k, wrap, unwrap, enc, dec, sens, extr, trus, wwt, 'trusted', ut>
        ) @ #t))) ∧
   (¬(∃ L_h k wrap unwrap enc dec sens extr trus wwt ut #t.
       Insert( <'obj', L_h>,
               <k, wrap, unwrap, enc, dec, sens, extr, trus, wwt, 'untrusted', ut>
       ) @ #t))"
/*
guarded formula characterizing all counter-examples:
"((∃ k m #t1.
    (DecUsing( k, m ) @ #t1)
   ∧
    (∀ h2 k2 #t2 #t3.
      (NewKey( h2, k2, 'on' ) @ #t2) ∧ (!KU( k2 ) @ #t3)
     ⇒
      ((¬(#t2 < #t1)) ∨ (¬(#t3 < #t1)))) ∧
    (∀ h2 #t2 #t3 #t4.
      (NewKey( h2, k, 'off' ) @ #t2) ∧ (!KU( k ) @ #t3) ∧ (!KU( m ) @ #t4)
     ⇒
      ((¬(#t2 < #t1)) ∨ (¬(#t3 < #t1)) ∨ (¬(#t4 < #t1)))) ∧
    (∀ #t2. (EncUsing( k, m ) @ #t2) ⇒ ¬(#t2 < #t1)) ∧
    (∀ h2 k2 #t2 #t3 a.
      (Unwrapped( h2, k2, a ) @ #t2) ∧ (!KU( k2 ) @ #t3)
     ⇒
      ((¬(#t2 < #t1)) ∨ (¬(#t3 < #t1)))) ∧
    (∀ #t2 #t3 h1 h2 k2.
      (WrapKey( h2, k2, 'on' ) @ #t2) ∧ (DecKey( h1, k2, 'on' ) @ #t3)
     ⇒
      ((¬(#t2 < #t1)) ∨ (¬(#t3 < #t1))))) ∨
  (∃ k #t2.
    (GetKeyValue( k ) @ #t2)
   ∧
    ∀ L_h #t1. (NewKey( L_h, k, 'off' ) @ #t1) ⇒ ⊥) ∨
  (∃ L_h k wrap unwrap enc dec sens extr trus wwt wt #t.
    (Insert( <'obj', L_h>,
             <k, wrap, unwrap, enc, dec, sens, extr, trus, wwt, wt, 'trusted'>
     ) @ #t)) ∨
  (∃ L_h k wrap unwrap enc dec sens extr trus wwt wt #t.
    (Insert( <'obj', L_h>,
             <k, wrap, unwrap, enc, dec, sens, extr, trus, wwt, wt, 'untrusted'>
     ) @ #t)) ∨
  (∃ L_h k wrap unwrap enc dec sens extr trus wwt ut #t.
    (Insert( <'obj', L_h>,
             <k, wrap, unwrap, enc, dec, sens, extr, trus, wwt, 'trusted', ut>
     ) @ #t)) ∨
  (∃ L_h k wrap unwrap enc dec sens extr trus wwt ut #t.
    (Insert( <'obj', L_h>,
             <k, wrap, unwrap, enc, dec, sens, extr, trus, wwt, 'untrusted', ut>
     ) @ #t)))"
*/
by sorry

lemma bad_keys [reuse, use_induction]:
  all-traces
  "∀ h2 k #t2 a.
    (Unwrapped( h2, k, a ) @ #t2) ⇒
    ((((∃ h1 #t1. (NewKey( h1, k, 'on' ) @ #t1) ∧ (#t1 < #t2)) ∨
       (∃ L_h k2 #t1 #t0.
         (((NewKey( L_h, k2, 'on' ) @ #t0) ∧ (!KU( k2 ) @ #t1)) ∧ (#t1 < #t2)) ∧
         (#t0 < #t2))) ∨
      (∃ #t0 #t1 h1 h2.1 k.1.
        (((WrapKey( h2.1, k.1, 'on' ) @ #t0) ∧ (DecKey( h1, k.1, 'on' ) @ #t1)) ∧
         (#t0 < #t2)) ∧
        (#t1 < #t2))) ∨
     (∃ #t0 #t1 h1 h2.1 k.1.
       (((UnwrapKey( h2.1, k.1, 'on' ) @ #t0) ∧
         (EncKey( h1, k.1, 'on' ) @ #t1)) ∧
        (#t0 < #t2)) ∧
       (#t1 < #t2)))"
/*
guarded formula characterizing all counter-examples:
"∃ h2 k #t2 a.
  (Unwrapped( h2, k, a ) @ #t2)
 ∧
  (∀ h1 #t1. (NewKey( h1, k, 'on' ) @ #t1) ⇒ ¬(#t1 < #t2)) ∧
  (∀ L_h k2 #t1 #t0.
    (NewKey( L_h, k2, 'on' ) @ #t0) ∧ (!KU( k2 ) @ #t1)
   ⇒
    ((¬(#t1 < #t2)) ∨ (¬(#t0 < #t2)))) ∧
  (∀ #t0 #t1 h1 h2.1 k.1.
    (WrapKey( h2.1, k.1, 'on' ) @ #t0) ∧ (DecKey( h1, k.1, 'on' ) @ #t1)
   ⇒
    ((¬(#t0 < #t2)) ∨ (¬(#t1 < #t2)))) ∧
  (∀ #t0 #t1 h1 h2.1 k.1.
    (UnwrapKey( h2.1, k.1, 'on' ) @ #t0) ∧ (EncKey( h1, k.1, 'on' ) @ #t1)
   ⇒
    ((¬(#t0 < #t2)) ∨ (¬(#t1 < #t2))))"
*/
by sorry

lemma no_key_is_wrap_and_dec__or_unwrap_and_dec_ind [use_induction,
                                                     reuse]:
  all-traces
  "∀ #t2 #t3 h1 h2 k.
    ((DecKey( h1, k, 'on' ) @ #t2) ∧ (WrapKey( h2, k, 'on' ) @ #t3)) ⇒
    ((∃ L_h k2 #t1 #t0.
       ((NewKey( L_h, k2, 'on' ) @ #t0) ∧ (!KU( k2 ) @ #t1)) ∧
       (((#t1 < #t3) ∧ (#t0 < #t3)) ∨ ((#t1 < #t2) ∧ (#t0 < #t2)))) ∨
     (∃ #t0 #t1 h1.1 h2.1 k.1.
       ((UnwrapKey( h2.1, k.1, 'on' ) @ #t0) ∧
        (EncKey( h1.1, k.1, 'on' ) @ #t1)) ∧
       (((#t0 < #t2) ∧ (#t1 < #t2)) ∨ ((#t0 < #t3) ∧ (#t1 < #t3)))))"
/*
guarded formula characterizing all counter-examples:
"∃ #t2 #t3 h1 h2 k.
  (DecKey( h1, k, 'on' ) @ #t2) ∧ (WrapKey( h2, k, 'on' ) @ #t3)
 ∧
  (∀ L_h k2 #t1 #t0.
    (NewKey( L_h, k2, 'on' ) @ #t0) ∧ (!KU( k2 ) @ #t1)
   ⇒
    (((¬(#t1 < #t3)) ∨ (¬(#t0 < #t3)))) ∧
    (((¬(#t1 < #t2)) ∨ (¬(#t0 < #t2))))) ∧
  (∀ #t0 #t1 h1.1 h2.1 k.1.
    (UnwrapKey( h2.1, k.1, 'on' ) @ #t0) ∧ (EncKey( h1.1, k.1, 'on' ) @ #t1)
   ⇒
    (((¬(#t0 < #t2)) ∨ (¬(#t1 < #t2)))) ∧
    (((¬(#t0 < #t3)) ∨ (¬(#t1 < #t3)))))"
*/
by sorry

lemma no_key_is_enc_and_unwrap [use_induction, reuse]:
  all-traces
  "∀ #t2 #t3 h1 h2 k.
    ((EncKey( h1, k, 'on' ) @ #t2) ∧ (UnwrapKey( h2, k, 'on' ) @ #t3)) ⇒
    (∃ L_h k2 #t1 #t0.
      ((NewKey( L_h, k2, 'on' ) @ #t0) ∧ (!KU( k2 ) @ #t1)) ∧
      (((#t1 < #t3) ∧ (#t0 < #t3)) ∨ ((#t1 < #t2) ∧ (#t0 < #t2))))"
/*
guarded formula characterizing all counter-examples:
"∃ #t2 #t3 h1 h2 k.
  (EncKey( h1, k, 'on' ) @ #t2) ∧ (UnwrapKey( h2, k, 'on' ) @ #t3)
 ∧
  ∀ L_h k2 #t1 #t0.
   (NewKey( L_h, k2, 'on' ) @ #t0) ∧ (!KU( k2 ) @ #t1)
  ⇒
   (((¬(#t1 < #t3)) ∨ (¬(#t0 < #t3)))) ∧
   (((¬(#t1 < #t2)) ∨ (¬(#t0 < #t2))))"
*/
by sorry

lemma cannot_obtain_key_ind [reuse, use_induction]:
  all-traces
  "¬(∃ #i #j L_h k. (NewKey( L_h, k, 'on' ) @ #i) ∧ (!KU( k ) @ #j))"
/*
guarded formula characterizing all counter-examples:
"∃ #i #j L_h k. (NewKey( L_h, k, 'on' ) @ #i) ∧ (!KU( k ) @ #j)"
*/
by sorry

lemma cannot_obtain_key:
  all-traces
  "¬(∃ #i #j L_h k. (NewKey( L_h, k, 'on' ) @ #i) ∧ (K( k ) @ #j))"
/*
guarded formula characterizing all counter-examples:
"∃ #i #j L_h k. (NewKey( L_h, k, 'on' ) @ #i) ∧ (K( k ) @ #j)"
*/
by sorry

// process: insert <'F_template', 'trusted'>,<'on', 'on', 'off', 'off', 'on', 'on', 'on', 'on', 'usage', 'usage' >;
rule (modulo E) Init[color=#ffffff,
                     issapicrule, role='Process']:
   [ ] --[ Init( ) ]-> [ State_( ) ]

// process: insert <'F_template', 'trusted'>,<'on', 'on', 'off', 'off', 'on', 'on', 'on', 'on', 'usage', 'usage' >;
rule (modulo E) insertFtemplatetrustedononoffoffononononusageusage_0_[color=#ffffff,
                                                                      issapicrule, role='Process']:
   [ State_( ) ]
  --[
  Insert( <'F_template', 'trusted'>,
          <'on', 'on', 'off', 'off', 'on', 'on', 'on', 'on', 'usage', 'usage'>
  )
  ]->
   [ State_1( ) ]

// process: insert <'F_template', 'usage'>,<'off', 'off', 'on', 'on', 'on', 'on', 'off', 'on', 'undef', 'undef'>;
rule (modulo E) insertFtemplateusageoffoffononononoffonundefundef_0_1[color=#ffffff,
                                                                      issapicrule, role='Process']:
   [ State_1( ) ]
  --[
  Insert( <'F_template', 'usage'>,
          <'off', 'off', 'on', 'on', 'on', 'on', 'off', 'on', 'undef', 'undef'>
  )
  ]->
   [ State_11( ) ]

// process: insert <'F_template', 'untrusted'>,<'off', 'off', 'on', 'on', 'off', 'on', 'off', 'off', 'undef', 'undef'>;
rule (modulo E) insertFtemplateuntrustedoffoffononoffonoffoffundefundef_0_11[color=#ffffff,
                                                                             issapicrule, role='Process']:
   [ State_11( ) ]
  --[
  Insert( <'F_template', 'untrusted'>,
          <'off', 'off', 'on', 'on', 'off', 'on', 'off', 'off', 'undef', 'undef'>
  )
  ]->
   [ State_111( ) ]

// process: !
rule (modulo E) p_0_111[color=#ffffff, issapicrule,
                        role='Process']:
   [ State_111( ) ] --> [ !Semistate_1111( ) ]

// process: !
rule (modulo E) p_1_111[color=#ffffff, issapicrule,
                        role='Process']:
   [ !Semistate_1111( ) ] --> [ State_1111( ) ]

// process: |
rule (modulo E) p_0_1111[color=#ffffff, issapicrule,
                         role='Process']:
   [ State_1111( ) ] --> [ State_11111( ), State_11112( ) ]

// process: |
rule (modulo E) p_0_11111[color=#ffffff, issapicrule,
                          role='Process']:
   [ State_11111( ) ] --> [ State_111111( ), State_111112( ) ]

// process: |
rule (modulo E) p_0_111111[color=#ffffff, issapicrule,
                           role='Process']:
   [ State_111111( ) ] --> [ State_1111111( ), State_1111112( ) ]

// process: |
rule (modulo E) p_0_1111111[color=#ffffff, issapicrule,
                            role='Process']:
   [ State_1111111( ) ] --> [ State_11111111( ), State_11111112( ) ]

// process: |
rule (modulo E) p_0_11111111[color=#ffffff, issapicrule,
                             role='Process']:
   [ State_11111111( ) ] --> [ State_111111111( ), State_111111112( ) ]

// process: create();
rule (modulo E) create_0_111111111[color=#ffffff,
                                   issapicrule, role='Process']:
   [ State_111111111( ) ] --> [ State_1111111111( ) ]

// process: in(<'create', atts.1, ptr.1>);
rule (modulo E) increateattsptr_0_1111111111[color=#638040, issapicrule,
                                             role='create']:
   [ State_1111111111( ), In( <'create', atts.1, ptr.1> ) ]
  -->
   [ State_11111111111( atts.1, ptr.1 ) ]

// process: lock 'device';
rule (modulo E) lockdevice_0_11111111111[color=#638040, issapicrule, role='create']:
   [ State_11111111111( atts.1, ptr.1 ), Fr( lock ) ]
  --[ Lock_0( '0', lock, 'device' ), Lock( '0', lock, 'device' ) ]->
   [ State_111111111111( lock, atts.1, ptr.1 ) ]

// process: new L_h.1;
rule (modulo E) newLh_0_111111111111[color=#638040,
                                     issapicrule, role='create']:
   [ State_111111111111( lock, atts.1, ptr.1 ), Fr( L_h.1 ) ]
  -->
   [ State_1111111111111( lock, L_h.1, atts.1, ptr.1 ) ]

// process: new k.1;
rule (modulo E) newk_0_1111111111111[color=#638040,
                                     issapicrule, role='create']:
   [ State_1111111111111( lock, L_h.1, atts.1, ptr.1 ), Fr( k.1 ) ]
  -->
   [ State_11111111111111( lock, L_h.1, atts.1, k.1, ptr.1 ) ]

// process: lookup <'F_template', ptr.1> as templ.1
rule (modulo E) lookupFtemplateptrastempl_0_11111111111111[color=#638040,
                                                           no_derivcheck, issapicrule, role='create']:
   [ State_11111111111111( lock, L_h.1, atts.1, k.1, ptr.1 ) ]
  --[ IsIn( <'F_template', ptr.1>, templ.1 ) ]->
   [ State_111111111111111( lock, L_h.1, atts.1, k.1, ptr.1, templ.1 ) ]

// process: lookup <'F_template', ptr.1> as templ.1
rule (modulo E) lookupFtemplateptrastempl_1_11111111111111[color=#638040,
                                                           no_derivcheck, issapicrule, role='create']:
   [ State_11111111111111( lock, L_h.1, atts.1, k.1, ptr.1 ) ]
  --[ IsNotSet( <'F_template', ptr.1> ) ]->
   [ State_111111111111112( lock, L_h.1, atts.1, k.1, ptr.1 ) ]

restriction Restr_ifPermitsattwraptemplattunwraptemplattenctemplattdectemplattsenstemplattextrtemplatttrustemplattwwttemplattwttemplattuttemplattwrapattsattunwrapattsattencattsattdecattsattsensattsattextrattsatttrusattsattwwtattsattwtattsattutatts_0_111111111111111_1:
  "∀ x #NOW x.1 x.2 x.3 x.4 x.5 x.6 x.7 x.8 x.9 x.10 x.11 x.12 x.13 x.14
     x.15 x.16 x.17 x.18 x.19.
    (Restr_ifPermitsattwraptemplattunwraptemplattenctemplattdectemplattsenstemplattextrtemplatttrustemplattwwttemplattwttemplattuttemplattwrapattsattunwrapattsattencattsattdecattsattsensattsattextrattsatttrusattsattwwtattsattwtattsattutatts_0_111111111111111_1( x,
                                                                                                                                                                                                                                                                      x.1,
                                                                                                                                                                                                                                                                      x.2,
                                                                                                                                                                                                                                                                      x.3,
                                                                                                                                                                                                                                                                      x.4,
                                                                                                                                                                                                                                                                      x.5,
                                                                                                                                                                                                                                                                      x.6,
                                                                                                                                                                                                                                                                      x.7,
                                                                                                                                                                                                                                                                      x.8,
                                                                                                                                                                                                                                                                      x.9,
                                                                                                                                                                                                                                                                      x.10,
                                                                                                                                                                                                                                                                      x.11,
                                                                                                                                                                                                                                                                      x.12,
                                                                                                                                                                                                                                                                      x.13,
                                                                                                                                                                                                                                                                      x.14,
                                                                                                                                                                                                                                                                      x.15,
                                                                                                                                                                                                                                                                      x.16,
                                                                                                                                                                                                                                                                      x.17,
                                                                                                                                                                                                                                                                      x.18,
                                                                                                                                                                                                                                                                      x.19
     ) @ #NOW) ⇒
    ((((((((((x = x.1) ∧ (x.2 = x.3)) ∧ (x.4 = x.5)) ∧ (x.6 = x.7)) ∧
          (x.8 = x.9)) ∧
         (x.10 = x.11)) ∧
        (x.12 = x.13)) ∧
       (x.14 = x.15)) ∧
      (x.16 = x.17)) ∧
     (x.18 = x.19))"
  // safety formula

// process: if Permits( attwrap(templ.1), attunwrap(templ.1), attenc(templ.1), attdec(templ.1), attsens(templ.1), attextr(templ.1), atttrus(templ.1), attwwt(templ.1), attwt(templ.1), attut(templ.1), attwrap(atts.1), attunwrap(atts.1), attenc(atts.1), attdec(atts.1), attsens(atts.1), attextr(atts.1), atttrus(atts.1), attwwt(atts.1), attwt(atts.1), attut(atts.1) )
rule (modulo E) ifPermitsattwraptemplattunwraptemplattenctemplattdectemplattsenstemplattextrtemplatttrustemplattwwttemplattwttemplattuttemplattwrapattsattunwrapattsattencattsattdecattsattsensattsattextrattsatttrusattsattwwtattsattwtattsattutatts_0_111111111111111[color=#638040,
                                                                                                                                                                                                                                                                        issapicrule,
                                                                                                                                                                                                                                                                        role='create']:
   [ State_111111111111111( lock, L_h.1, atts.1, k.1, ptr.1, templ.1 ) ]
  --[
  Restr_ifPermitsattwraptemplattunwraptemplattenctemplattdectemplattsenstemplattextrtemplatttrustemplattwwttemplattwttemplattuttemplattwrapattsattunwrapattsattencattsattdecattsattsensattsattextrattsatttrusattsattwwtattsattwtattsattutatts_0_111111111111111_1( attwrap(templ.1),
                                                                                                                                                                                                                                                                   attwrap(atts.1),
                                                                                                                                                                                                                                                                   attunwrap(templ.1),
                                                                                                                                                                                                                                                                   attunwrap(atts.1),
                                                                                                                                                                                                                                                                   attenc(templ.1),
                                                                                                                                                                                                                                                                   attenc(atts.1),
                                                                                                                                                                                                                                                                   attdec(templ.1),
                                                                                                                                                                                                                                                                   attdec(atts.1),
                                                                                                                                                                                                                                                                   attsens(templ.1),
                                                                                                                                                                                                                                                                   attsens(atts.1),
                                                                                                                                                                                                                                                                   attextr(templ.1),
                                                                                                                                                                                                                                                                   attextr(atts.1),
                                                                                                                                                                                                                                                                   atttrus(templ.1),
                                                                                                                                                                                                                                                                   atttrus(atts.1),
                                                                                                                                                                                                                                                                   attwwt(templ.1),
                                                                                                                                                                                                                                                                   attwwt(atts.1),
                                                                                                                                                                                                                                                                   attwt(templ.1),
                                                                                                                                                                                                                                                                   attwt(atts.1),
                                                                                                                                                                                                                                                                   attut(templ.1),
                                                                                                                                                                                                                                                                   attut(atts.1)
  )
  ]->
   [ State_1111111111111111( lock, L_h.1, atts.1, k.1, ptr.1, templ.1 ) ]

restriction Restr_ifPermitsattwraptemplattunwraptemplattenctemplattdectemplattsenstemplattextrtemplatttrustemplattwwttemplattwttemplattuttemplattwrapattsattunwrapattsattencattsattdecattsattsensattsattextrattsatttrusattsattwwtattsattwtattsattutatts_1_111111111111111_1:
  "∀ x #NOW x.1 x.2 x.3 x.4 x.5 x.6 x.7 x.8 x.9 x.10 x.11 x.12 x.13 x.14
     x.15 x.16 x.17 x.18 x.19.
    (Restr_ifPermitsattwraptemplattunwraptemplattenctemplattdectemplattsenstemplattextrtemplatttrustemplattwwttemplattwttemplattuttemplattwrapattsattunwrapattsattencattsattdecattsattsensattsattextrattsatttrusattsattwwtattsattwtattsattutatts_1_111111111111111_1( x,
                                                                                                                                                                                                                                                                      x.1,
                                                                                                                                                                                                                                                                      x.2,
                                                                                                                                                                                                                                                                      x.3,
                                                                                                                                                                                                                                                                      x.4,
                                                                                                                                                                                                                                                                      x.5,
                                                                                                                                                                                                                                                                      x.6,
                                                                                                                                                                                                                                                                      x.7,
                                                                                                                                                                                                                                                                      x.8,
                                                                                                                                                                                                                                                                      x.9,
                                                                                                                                                                                                                                                                      x.10,
                                                                                                                                                                                                                                                                      x.11,
                                                                                                                                                                                                                                                                      x.12,
                                                                                                                                                                                                                                                                      x.13,
                                                                                                                                                                                                                                                                      x.14,
                                                                                                                                                                                                                                                                      x.15,
                                                                                                                                                                                                                                                                      x.16,
                                                                                                                                                                                                                                                                      x.17,
                                                                                                                                                                                                                                                                      x.18,
                                                                                                                                                                                                                                                                      x.19
     ) @ #NOW) ⇒
    (¬((((((((((x = x.1) ∧ (x.2 = x.3)) ∧ (x.4 = x.5)) ∧ (x.6 = x.7)) ∧
            (x.8 = x.9)) ∧
           (x.10 = x.11)) ∧
          (x.12 = x.13)) ∧
         (x.14 = x.15)) ∧
        (x.16 = x.17)) ∧
       (x.18 = x.19)))"
  // safety formula

// process: if Permits( attwrap(templ.1), attunwrap(templ.1), attenc(templ.1), attdec(templ.1), attsens(templ.1), attextr(templ.1), atttrus(templ.1), attwwt(templ.1), attwt(templ.1), attut(templ.1), attwrap(atts.1), attunwrap(atts.1), attenc(atts.1), attdec(atts.1), attsens(atts.1), attextr(atts.1), atttrus(atts.1), attwwt(atts.1), attwt(atts.1), attut(atts.1) )
rule (modulo E) ifPermitsattwraptemplattunwraptemplattenctemplattdectemplattsenstemplattextrtemplatttrustemplattwwttemplattwttemplattuttemplattwrapattsattunwrapattsattencattsattdecattsattsensattsattextrattsatttrusattsattwwtattsattwtattsattutatts_1_111111111111111[color=#638040,
                                                                                                                                                                                                                                                                        issapicrule,
                                                                                                                                                                                                                                                                        role='create']:
   [ State_111111111111111( lock, L_h.1, atts.1, k.1, ptr.1, templ.1 ) ]
  --[
  Restr_ifPermitsattwraptemplattunwraptemplattenctemplattdectemplattsenstemplattextrtemplatttrustemplattwwttemplattwttemplattuttemplattwrapattsattunwrapattsattencattsattdecattsattsensattsattextrattsatttrusattsattwwtattsattwtattsattutatts_1_111111111111111_1( attwrap(templ.1),
                                                                                                                                                                                                                                                                   attwrap(atts.1),
                                                                                                                                                                                                                                                                   attunwrap(templ.1),
                                                                                                                                                                                                                                                                   attunwrap(atts.1),
                                                                                                                                                                                                                                                                   attenc(templ.1),
                                                                                                                                                                                                                                                                   attenc(atts.1),
                                                                                                                                                                                                                                                                   attdec(templ.1),
                                                                                                                                                                                                                                                                   attdec(atts.1),
                                                                                                                                                                                                                                                                   attsens(templ.1),
                                                                                                                                                                                                                                                                   attsens(atts.1),
                                                                                                                                                                                                                                                                   attextr(templ.1),
                                                                                                                                                                                                                                                                   attextr(atts.1),
                                                                                                                                                                                                                                                                   atttrus(templ.1),
                                                                                                                                                                                                                                                                   atttrus(atts.1),
                                                                                                                                                                                                                                                                   attwwt(templ.1),
                                                                                                                                                                                                                                                                   attwwt(atts.1),
                                                                                                                                                                                                                                                                   attwt(templ.1),
                                                                                                                                                                                                                                                                   attwt(atts.1),
                                                                                                                                                                                                                                                                   attut(templ.1),
                                                                                                                                                                                                                                                                   attut(atts.1)
  )
  ]->
   [ State_1111111111111112( lock, L_h.1, atts.1, k.1, ptr.1, templ.1 ) ]

// process: event NewKey( L_h.1, k.1, attsens(atts.1) );
rule (modulo E) eventNewKeyLhkattsensatts_0_1111111111111111[color=#638040,
                                                             issapicrule, role='create']:
   [ State_1111111111111111( lock, L_h.1, atts.1, k.1, ptr.1, templ.1 ) ]
  --[ NewKey( L_h.1, k.1, attsens(atts.1) ) ]->
   [ State_11111111111111111( lock, L_h.1, atts.1, k.1, ptr.1, templ.1 ) ]

// process: insert <'obj', L_h.1>,<k.1, atts.1>;
rule (modulo E) insertobjLhkatts_0_11111111111111111[color=#638040,
                                                     issapicrule, role='create']:
   [ State_11111111111111111( lock, L_h.1, atts.1, k.1, ptr.1, templ.1 ) ]
  --[ Insert( <'obj', L_h.1>, <k.1, atts.1> ) ]->
   [ State_111111111111111111( lock, L_h.1, atts.1, k.1, ptr.1, templ.1 ) ]

// process: event WrapKey( L_h.1, k.1, attwrap(atts.1) );
rule (modulo E) eventWrapKeyLhkattwrapatts_0_111111111111111111[color=#638040,
                                                                issapicrule, role='create']:
   [ State_111111111111111111( lock, L_h.1, atts.1, k.1, ptr.1, templ.1 ) ]
  --[ WrapKey( L_h.1, k.1, attwrap(atts.1) ) ]->
   [ State_1111111111111111111( lock, L_h.1, atts.1, k.1, ptr.1, templ.1 ) ]

// process: event DecKey( L_h.1, k.1, attdec(atts.1) );
rule (modulo E) eventDecKeyLhkattdecatts_0_1111111111111111111[color=#638040,
                                                               issapicrule, role='create']:
   [ State_1111111111111111111( lock, L_h.1, atts.1, k.1, ptr.1, templ.1 ) ]
  --[ DecKey( L_h.1, k.1, attdec(atts.1) ) ]->
   [ State_11111111111111111111( lock, L_h.1, atts.1, k.1, ptr.1, templ.1 )
   ]

// process: event EncKey( L_h.1, k.1, attenc(atts.1) );
rule (modulo E) eventEncKeyLhkattencatts_0_11111111111111111111[color=#638040,
                                                                issapicrule, role='create']:
   [ State_11111111111111111111( lock, L_h.1, atts.1, k.1, ptr.1, templ.1 )
   ]
  --[ EncKey( L_h.1, k.1, attenc(atts.1) ) ]->
   [ State_111111111111111111111( lock, L_h.1, atts.1, k.1, ptr.1, templ.1 )
   ]

// process: event UnwrapKey( L_h.1, k.1, attunwrap(atts.1) );
rule (modulo E) eventUnwrapKeyLhkattunwrapatts_0_111111111111111111111[color=#638040,
                                                                       issapicrule, role='create']:
   [ State_111111111111111111111( lock, L_h.1, atts.1, k.1, ptr.1, templ.1 )
   ]
  --[ UnwrapKey( L_h.1, k.1, attunwrap(atts.1) ) ]->
   [
   State_1111111111111111111111( lock, L_h.1, atts.1, k.1, ptr.1, templ.1 )
   ]

// process: out(L_h.1);
rule (modulo E) outLh_0_1111111111111111111111[color=#638040, issapicrule, role='create']:
   [
   State_1111111111111111111111( lock, L_h.1, atts.1, k.1, ptr.1, templ.1 )
   ]
  -->
   [
   State_11111111111111111111111( lock, L_h.1, atts.1, k.1, ptr.1, templ.1
   ),
   Out( L_h.1 )
   ]

// process: unlock 'device';
rule (modulo E) unlockdevice_0_11111111111111111111111[color=#638040, issapicrule,
                                                       role='create']:
   [
   State_11111111111111111111111( lock, L_h.1, atts.1, k.1, ptr.1, templ.1 )
   ]
  --[ Unlock_0( '0', lock, 'device' ), Unlock( '0', lock, 'device' ) ]->
   [
   State_111111111111111111111111( lock, L_h.1, atts.1, k.1, ptr.1, templ.1
   )
   ]

// process: 0
rule (modulo E) p_0_111111111111111111111111[color=#638040,
                                             issapicrule, role='create']:
   [
   State_111111111111111111111111( lock, L_h.1, atts.1, k.1, ptr.1, templ.1
   )
   ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_1111111111111112[color=#638040,
                                     issapicrule, role='create']:
   [ State_1111111111111112( lock, L_h.1, atts.1, k.1, ptr.1, templ.1 ) ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_111111111111112[color=#638040,
                                    issapicrule, role='create']:
   [ State_111111111111112( lock, L_h.1, atts.1, k.1, ptr.1 ) ] --> [ ]

// process: decrypt();
rule (modulo E) decrypt_0_111111112[color=#ffffff,
                                    issapicrule, role='Process']:
   [ State_111111112( ) ] --> [ State_1111111121( ) ]

// process: in(<L_h.2, senc(m.1, k.2)>);
rule (modulo E) inLhsencmk_0_1111111121[color=#414080, issapicrule, role='decrypt']:
   [ State_1111111121( ), In( <L_h.2, senc(m.1, k.2)> ) ]
  -->
   [ State_11111111211( m.1, L_h.2, k.2 ) ]

// process: lock 'device';
rule (modulo E) lockdevice_0_11111111211[color=#414080, issapicrule, role='decrypt']:
   [ State_11111111211( m.1, L_h.2, k.2 ), Fr( lock.1 ) ]
  --[ Lock_1( '1', lock.1, 'device' ), Lock( '1', lock.1, 'device' ) ]->
   [ State_111111112111( lock.1, m.1, L_h.2, k.2 ) ]

// process: lookup <'obj', L_h.2> as v.1
rule (modulo E) lookupobjLhasv_0_111111112111[color=#414080, no_derivcheck,
                                              issapicrule, role='decrypt']:
   [ State_111111112111( lock.1, m.1, L_h.2, k.2 ) ]
  --[ IsIn( <'obj', L_h.2>, v.1 ) ]->
   [ State_1111111121111( lock.1, m.1, v.1, L_h.2, k.2 ) ]

// process: lookup <'obj', L_h.2> as v.1
rule (modulo E) lookupobjLhasv_1_111111112111[color=#414080, no_derivcheck,
                                              issapicrule, role='decrypt']:
   [ State_111111112111( lock.1, m.1, L_h.2, k.2 ) ]
  --[ IsNotSet( <'obj', L_h.2> ) ]->
   [ State_1111111121112( lock.1, m.1, L_h.2, k.2 ) ]

restriction Restr_ifCandecryptattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_0_1111111121111_1:
  "∀ x #NOW.
    (Restr_ifCandecryptattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_0_1111111121111_1( x
     ) @ #NOW) ⇒
    (x = 'on')"
  // safety formula

// process: if Can_decrypt( attwrap(tem(v.1)), attunwrap(tem(v.1)), attenc(tem(v.1)), attdec(tem(v.1)), attsens(tem(v.1)), attextr(tem(v.1)), atttrus(tem(v.1)), attwwt(tem(v.1)), attwt(tem(v.1)), attut(tem(v.1)) )
rule (modulo E) ifCandecryptattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_0_1111111121111[color=#414080,
                                                                                                                                                      issapicrule,
                                                                                                                                                      role='decrypt']:
   [ State_1111111121111( lock.1, m.1, v.1, L_h.2, k.2 ) ]
  --[
  Restr_ifCandecryptattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_0_1111111121111_1( attdec(tem(v.1))
  )
  ]->
   [ State_11111111211111( lock.1, m.1, v.1, L_h.2, k.2 ) ]

restriction Restr_ifCandecryptattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_1_1111111121111_1:
  "∀ x #NOW.
    (Restr_ifCandecryptattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_1_1111111121111_1( x
     ) @ #NOW) ⇒
    (¬(x = 'on'))"
  // safety formula

// process: if Can_decrypt( attwrap(tem(v.1)), attunwrap(tem(v.1)), attenc(tem(v.1)), attdec(tem(v.1)), attsens(tem(v.1)), attextr(tem(v.1)), atttrus(tem(v.1)), attwwt(tem(v.1)), attwt(tem(v.1)), attut(tem(v.1)) )
rule (modulo E) ifCandecryptattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_1_1111111121111[color=#414080,
                                                                                                                                                      issapicrule,
                                                                                                                                                      role='decrypt']:
   [ State_1111111121111( lock.1, m.1, v.1, L_h.2, k.2 ) ]
  --[
  Restr_ifCandecryptattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_1_1111111121111_1( attdec(tem(v.1))
  )
  ]->
   [ State_11111111211112( lock.1, m.1, v.1, L_h.2, k.2 ) ]

// process: if key(v.1)=k.2
rule (modulo E) ifkeyvk_0_11111111211111[color=#414080, issapicrule, role='decrypt']:
   [ State_11111111211111( lock.1, m.1, v.1, L_h.2, k.2 ) ]
  --[ Pred_Eq( key(v.1), k.2 ) ]->
   [ State_111111112111111( lock.1, m.1, v.1, L_h.2, k.2 ) ]

// process: if key(v.1)=k.2
rule (modulo E) ifkeyvk_1_11111111211111[color=#414080, issapicrule, role='decrypt']:
   [ State_11111111211111( lock.1, m.1, v.1, L_h.2, k.2 ) ]
  --[ Pred_Not_Eq( key(v.1), k.2 ) ]->
   [ State_111111112111112( lock.1, m.1, v.1, L_h.2, k.2 ) ]

// process: event DecUsing( k.2, m.1 );
rule (modulo E) eventDecUsingkm_0_111111112111111[color=#414080, issapicrule,
                                                  role='decrypt']:
   [ State_111111112111111( lock.1, m.1, v.1, L_h.2, k.2 ) ]
  --[ DecUsing( k.2, m.1 ) ]->
   [ State_1111111121111111( lock.1, m.1, v.1, L_h.2, k.2 ) ]

// process: out(m.1);
rule (modulo E) outm_0_1111111121111111[color=#414080, issapicrule, role='decrypt']:
   [ State_1111111121111111( lock.1, m.1, v.1, L_h.2, k.2 ) ]
  -->
   [ State_11111111211111111( lock.1, m.1, v.1, L_h.2, k.2 ), Out( m.1 ) ]

// process: unlock 'device';
rule (modulo E) unlockdevice_0_11111111211111111[color=#414080, issapicrule, role='decrypt']:
   [ State_11111111211111111( lock.1, m.1, v.1, L_h.2, k.2 ) ]
  --[ Unlock_1( '1', lock.1, 'device' ), Unlock( '1', lock.1, 'device' )
  ]->
   [ State_111111112111111111( lock.1, m.1, v.1, L_h.2, k.2 ) ]

// process: 0
rule (modulo E) p_0_111111112111111111[color=#414080,
                                       issapicrule, role='decrypt']:
   [ State_111111112111111111( lock.1, m.1, v.1, L_h.2, k.2 ) ] --> [ ]

// process: 0
rule (modulo E) p_0_111111112111112[color=#414080,
                                    issapicrule, role='decrypt']:
   [ State_111111112111112( lock.1, m.1, v.1, L_h.2, k.2 ) ] --> [ ]

// process: 0
rule (modulo E) p_0_11111111211112[color=#414080,
                                   issapicrule, role='decrypt']:
   [ State_11111111211112( lock.1, m.1, v.1, L_h.2, k.2 ) ] --> [ ]

// process: 0
rule (modulo E) p_0_1111111121112[color=#414080,
                                  issapicrule, role='decrypt']:
   [ State_1111111121112( lock.1, m.1, L_h.2, k.2 ) ] --> [ ]

// process: encrypt();
rule (modulo E) encrypt_0_11111112[color=#ffffff,
                                   issapicrule, role='Process']:
   [ State_11111112( ) ] --> [ State_111111121( ) ]

// process: in(<L_h.3, m.2>);
rule (modulo E) inLhm_0_111111121[color=#408075, issapicrule, role='encrypt']:
   [ State_111111121( ), In( <L_h.3, m.2> ) ]
  -->
   [ State_1111111211( m.2, L_h.3 ) ]

// process: lock 'device';
rule (modulo E) lockdevice_0_1111111211[color=#408075, issapicrule, role='encrypt']:
   [ State_1111111211( m.2, L_h.3 ), Fr( lock.2 ) ]
  --[ Lock_2( '2', lock.2, 'device' ), Lock( '2', lock.2, 'device' ) ]->
   [ State_11111112111( lock.2, m.2, L_h.3 ) ]

// process: lookup <'obj', L_h.3> as v.2
rule (modulo E) lookupobjLhasv_0_11111112111[color=#408075, no_derivcheck,
                                             issapicrule, role='encrypt']:
   [ State_11111112111( lock.2, m.2, L_h.3 ) ]
  --[ IsIn( <'obj', L_h.3>, v.2 ) ]->
   [ State_111111121111( lock.2, m.2, v.2, L_h.3 ) ]

// process: lookup <'obj', L_h.3> as v.2
rule (modulo E) lookupobjLhasv_1_11111112111[color=#408075, no_derivcheck,
                                             issapicrule, role='encrypt']:
   [ State_11111112111( lock.2, m.2, L_h.3 ) ]
  --[ IsNotSet( <'obj', L_h.3> ) ]->
   [ State_111111121112( lock.2, m.2, L_h.3 ) ]

restriction Restr_ifCanencryptattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_0_111111121111_1:
  "∀ x #NOW.
    (Restr_ifCanencryptattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_0_111111121111_1( x
     ) @ #NOW) ⇒
    (x = 'on')"
  // safety formula

// process: if Can_encrypt( attwrap(tem(v.2)), attunwrap(tem(v.2)), attenc(tem(v.2)), attdec(tem(v.2)), attsens(tem(v.2)), attextr(tem(v.2)), atttrus(tem(v.2)), attwwt(tem(v.2)), attwt(tem(v.2)), attut(tem(v.2)) )
rule (modulo E) ifCanencryptattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_0_111111121111[color=#408075,
                                                                                                                                                     issapicrule,
                                                                                                                                                     role='encrypt']:
   [ State_111111121111( lock.2, m.2, v.2, L_h.3 ) ]
  --[
  Restr_ifCanencryptattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_0_111111121111_1( attenc(tem(v.2))
  )
  ]->
   [ State_1111111211111( lock.2, m.2, v.2, L_h.3 ) ]

restriction Restr_ifCanencryptattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_1_111111121111_1:
  "∀ x #NOW.
    (Restr_ifCanencryptattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_1_111111121111_1( x
     ) @ #NOW) ⇒
    (¬(x = 'on'))"
  // safety formula

// process: if Can_encrypt( attwrap(tem(v.2)), attunwrap(tem(v.2)), attenc(tem(v.2)), attdec(tem(v.2)), attsens(tem(v.2)), attextr(tem(v.2)), atttrus(tem(v.2)), attwwt(tem(v.2)), attwt(tem(v.2)), attut(tem(v.2)) )
rule (modulo E) ifCanencryptattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_1_111111121111[color=#408075,
                                                                                                                                                     issapicrule,
                                                                                                                                                     role='encrypt']:
   [ State_111111121111( lock.2, m.2, v.2, L_h.3 ) ]
  --[
  Restr_ifCanencryptattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_1_111111121111_1( attenc(tem(v.2))
  )
  ]->
   [ State_1111111211112( lock.2, m.2, v.2, L_h.3 ) ]

// process: event EncUsing( key(v.2), m.2 );
rule (modulo E) eventEncUsingkeyvm_0_1111111211111[color=#408075, issapicrule,
                                                   role='encrypt']:
   [ State_1111111211111( lock.2, m.2, v.2, L_h.3 ) ]
  --[ EncUsing( key(v.2), m.2 ) ]->
   [ State_11111112111111( lock.2, m.2, v.2, L_h.3 ) ]

// process: out(senc(m.2, key(v.2)));
rule (modulo E) outsencmkeyv_0_11111112111111[color=#408075, issapicrule,
                                              role='encrypt']:
   [ State_11111112111111( lock.2, m.2, v.2, L_h.3 ) ]
  -->
   [
   State_111111121111111( lock.2, m.2, v.2, L_h.3 ),
   Out( senc(m.2, key(v.2)) )
   ]

// process: unlock 'device';
rule (modulo E) unlockdevice_0_111111121111111[color=#408075, issapicrule, role='encrypt']:
   [ State_111111121111111( lock.2, m.2, v.2, L_h.3 ) ]
  --[ Unlock_2( '2', lock.2, 'device' ), Unlock( '2', lock.2, 'device' )
  ]->
   [ State_1111111211111111( lock.2, m.2, v.2, L_h.3 ) ]

// process: 0
rule (modulo E) p_0_1111111211111111[color=#408075,
                                     issapicrule, role='encrypt']:
   [ State_1111111211111111( lock.2, m.2, v.2, L_h.3 ) ] --> [ ]

// process: 0
rule (modulo E) p_0_1111111211112[color=#408075,
                                  issapicrule, role='encrypt']:
   [ State_1111111211112( lock.2, m.2, v.2, L_h.3 ) ] --> [ ]

// process: 0
rule (modulo E) p_0_111111121112[color=#408075, issapicrule,
                                 role='encrypt']:
   [ State_111111121112( lock.2, m.2, L_h.3 ) ] --> [ ]

// process: wrap();
rule (modulo E) wrap_0_1111112[color=#ffffff,
                               issapicrule, role='Process']:
   [ State_1111112( ) ] --> [ State_11111121( ) ]

// process: in(<h1.1, h2.1>);
rule (modulo E) inhh_0_11111121[color=#806040, issapicrule, role='wrap']:
   [ State_11111121( ), In( <h1.1, h2.1> ) ]
  -->
   [ State_111111211( h1.1, h2.1 ) ]

// process: lock 'device';
rule (modulo E) lockdevice_0_111111211[color=#806040, issapicrule, role='wrap']:
   [ State_111111211( h1.1, h2.1 ), Fr( lock.3 ) ]
  --[ Lock_3( '3', lock.3, 'device' ), Lock( '3', lock.3, 'device' ) ]->
   [ State_1111112111( h1.1, h2.1, lock.3 ) ]

// process: lookup <'obj', h1.1> as v1.1
rule (modulo E) lookupobjhasv_0_1111112111[color=#806040, no_derivcheck, issapicrule,
                                           role='wrap']:
   [ State_1111112111( h1.1, h2.1, lock.3 ) ]
  --[ IsIn( <'obj', h1.1>, v1.1 ) ]->
   [ State_11111121111( h1.1, h2.1, v1.1, lock.3 ) ]

// process: lookup <'obj', h1.1> as v1.1
rule (modulo E) lookupobjhasv_1_1111112111[color=#806040, no_derivcheck, issapicrule,
                                           role='wrap']:
   [ State_1111112111( h1.1, h2.1, lock.3 ) ]
  --[ IsNotSet( <'obj', h1.1> ) ]->
   [ State_11111121112( h1.1, h2.1, lock.3 ) ]

// process: lookup <'obj', h2.1> as v2.1
rule (modulo E) lookupobjhasv_0_11111121111[color=#806040, no_derivcheck,
                                            issapicrule, role='wrap']:
   [ State_11111121111( h1.1, h2.1, v1.1, lock.3 ) ]
  --[ IsIn( <'obj', h2.1>, v2.1 ) ]->
   [ State_111111211111( h1.1, h2.1, v1.1, v2.1, lock.3 ) ]

// process: lookup <'obj', h2.1> as v2.1
rule (modulo E) lookupobjhasv_1_11111121111[color=#806040, no_derivcheck,
                                            issapicrule, role='wrap']:
   [ State_11111121111( h1.1, h2.1, v1.1, lock.3 ) ]
  --[ IsNotSet( <'obj', h2.1> ) ]->
   [ State_111111211112( h1.1, h2.1, v1.1, lock.3 ) ]

restriction Restr_ifCanwrapattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemvattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_0_111111211111_1:
  "∀ x #NOW x.1 x.2 x.3 x.4.
    (Restr_ifCanwrapattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemvattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_0_111111211111_1( x,
                                                                                                                                                                                                                                                         x.1,
                                                                                                                                                                                                                                                         x.2,
                                                                                                                                                                                                                                                         x.3,
                                                                                                                                                                                                                                                         x.4
     ) @ #NOW) ⇒
    (((x = 'on') ∧ (x.1 = 'on')) ∧
     ((x.2 = 'off') ∨ ((x.3 = 'on') ∧ (x.4 = 'on'))))"
  // safety formula

// process: if Can_wrap( attwrap(tem(v1.1)), attunwrap(tem(v1.1)), attenc(tem(v1.1)), attdec(tem(v1.1)), attsens(tem(v1.1)), attextr(tem(v1.1)), atttrus(tem(v1.1)), attwwt(tem(v1.1)), attwt(tem(v1.1)), attut(tem(v1.1)), attwrap(tem(v2.1)), attunwrap(tem(v2.1)), attenc(tem(v2.1)), attdec(tem(v2.1)), attsens(tem(v2.1)), attextr(tem(v2.1)), atttrus(tem(v2.1)), attwwt(tem(v2.1)), attwt(tem(v2.1)), attut(tem(v2.1)) )
rule (modulo E) ifCanwrapattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemvattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_0_111111211111[color=#806040,
                                                                                                                                                                                                                                                           issapicrule,
                                                                                                                                                                                                                                                           role='wrap']:
   [ State_111111211111( h1.1, h2.1, v1.1, v2.1, lock.3 ) ]
  --[
  Restr_ifCanwrapattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemvattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_0_111111211111_1( attwrap(tem(v1.1)),
                                                                                                                                                                                                                                                      attextr(tem(v2.1)),
                                                                                                                                                                                                                                                      attwwt(tem(v2.1)),
                                                                                                                                                                                                                                                      attwwt(tem(v2.1)),
                                                                                                                                                                                                                                                      atttrus(tem(v1.1))
  )
  ]->
   [ State_1111112111111( h1.1, h2.1, v1.1, v2.1, lock.3 ) ]

restriction Restr_ifCanwrapattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemvattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_1_111111211111_1:
  "∀ x #NOW x.1 x.2 x.3 x.4.
    (Restr_ifCanwrapattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemvattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_1_111111211111_1( x,
                                                                                                                                                                                                                                                         x.1,
                                                                                                                                                                                                                                                         x.2,
                                                                                                                                                                                                                                                         x.3,
                                                                                                                                                                                                                                                         x.4
     ) @ #NOW) ⇒
    (¬(((x = 'on') ∧ (x.1 = 'on')) ∧
       ((x.2 = 'off') ∨ ((x.3 = 'on') ∧ (x.4 = 'on')))))"
  // safety formula

// process: if Can_wrap( attwrap(tem(v1.1)), attunwrap(tem(v1.1)), attenc(tem(v1.1)), attdec(tem(v1.1)), attsens(tem(v1.1)), attextr(tem(v1.1)), atttrus(tem(v1.1)), attwwt(tem(v1.1)), attwt(tem(v1.1)), attut(tem(v1.1)), attwrap(tem(v2.1)), attunwrap(tem(v2.1)), attenc(tem(v2.1)), attdec(tem(v2.1)), attsens(tem(v2.1)), attextr(tem(v2.1)), atttrus(tem(v2.1)), attwwt(tem(v2.1)), attwt(tem(v2.1)), attut(tem(v2.1)) )
rule (modulo E) ifCanwrapattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemvattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_1_111111211111[color=#806040,
                                                                                                                                                                                                                                                           issapicrule,
                                                                                                                                                                                                                                                           role='wrap']:
   [ State_111111211111( h1.1, h2.1, v1.1, v2.1, lock.3 ) ]
  --[
  Restr_ifCanwrapattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemvattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_1_111111211111_1( attwrap(tem(v1.1)),
                                                                                                                                                                                                                                                      attextr(tem(v2.1)),
                                                                                                                                                                                                                                                      attwwt(tem(v2.1)),
                                                                                                                                                                                                                                                      attwwt(tem(v2.1)),
                                                                                                                                                                                                                                                      atttrus(tem(v1.1))
  )
  ]->
   [ State_1111112111112( h1.1, h2.1, v1.1, v2.1, lock.3 ) ]

// process: lookup <'F_template', attwt(tem(v1.1))> as wt.1
rule (modulo E) lookupFtemplateattwttemvaswt_0_1111112111111[color=#806040,
                                                             no_derivcheck, issapicrule, role='wrap']:
   [ State_1111112111111( h1.1, h2.1, v1.1, v2.1, lock.3 ) ]
  --[ IsIn( <'F_template', attwt(tem(v1.1))>, wt.1 ) ]->
   [ State_11111121111111( h1.1, h2.1, v1.1, v2.1, wt.1, lock.3 ) ]

// process: lookup <'F_template', attwt(tem(v1.1))> as wt.1
rule (modulo E) lookupFtemplateattwttemvaswt_1_1111112111111[color=#806040,
                                                             no_derivcheck, issapicrule, role='wrap']:
   [ State_1111112111111( h1.1, h2.1, v1.1, v2.1, lock.3 ) ]
  --[ IsNotSet( <'F_template', attwt(tem(v1.1))> ) ]->
   [ State_11111121111112( h1.1, h2.1, v1.1, v2.1, lock.3 ) ]

restriction Restr_ifPermitsattwrapwtattunwrapwtattencwtattdecwtattsenswtattextrwtatttruswtattwwtwtattwtwtattutwtattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_0_11111121111111_1:
  "∀ x #NOW x.1 x.2 x.3 x.4 x.5 x.6 x.7 x.8 x.9 x.10 x.11 x.12 x.13 x.14
     x.15 x.16 x.17 x.18 x.19.
    (Restr_ifPermitsattwrapwtattunwrapwtattencwtattdecwtattsenswtattextrwtatttruswtattwwtwtattwtwtattutwtattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_0_11111121111111_1( x,
                                                                                                                                                                                                                                       x.1,
                                                                                                                                                                                                                                       x.2,
                                                                                                                                                                                                                                       x.3,
                                                                                                                                                                                                                                       x.4,
                                                                                                                                                                                                                                       x.5,
                                                                                                                                                                                                                                       x.6,
                                                                                                                                                                                                                                       x.7,
                                                                                                                                                                                                                                       x.8,
                                                                                                                                                                                                                                       x.9,
                                                                                                                                                                                                                                       x.10,
                                                                                                                                                                                                                                       x.11,
                                                                                                                                                                                                                                       x.12,
                                                                                                                                                                                                                                       x.13,
                                                                                                                                                                                                                                       x.14,
                                                                                                                                                                                                                                       x.15,
                                                                                                                                                                                                                                       x.16,
                                                                                                                                                                                                                                       x.17,
                                                                                                                                                                                                                                       x.18,
                                                                                                                                                                                                                                       x.19
     ) @ #NOW) ⇒
    ((((((((((x = x.1) ∧ (x.2 = x.3)) ∧ (x.4 = x.5)) ∧ (x.6 = x.7)) ∧
          (x.8 = x.9)) ∧
         (x.10 = x.11)) ∧
        (x.12 = x.13)) ∧
       (x.14 = x.15)) ∧
      (x.16 = x.17)) ∧
     (x.18 = x.19))"
  // safety formula

// process: if Permits( attwrap(wt.1), attunwrap(wt.1), attenc(wt.1), attdec(wt.1), attsens(wt.1), attextr(wt.1), atttrus(wt.1), attwwt(wt.1), attwt(wt.1), attut(wt.1), attwrap(tem(v2.1)), attunwrap(tem(v2.1)), attenc(tem(v2.1)), attdec(tem(v2.1)), attsens(tem(v2.1)), attextr(tem(v2.1)), atttrus(tem(v2.1)), attwwt(tem(v2.1)), attwt(tem(v2.1)), attut(tem(v2.1)) )
rule (modulo E) ifPermitsattwrapwtattunwrapwtattencwtattdecwtattsenswtattextrwtatttruswtattwwtwtattwtwtattutwtattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_0_11111121111111[color=#806040,
                                                                                                                                                                                                                                         issapicrule,
                                                                                                                                                                                                                                         role='wrap']:
   [ State_11111121111111( h1.1, h2.1, v1.1, v2.1, wt.1, lock.3 ) ]
  --[
  Restr_ifPermitsattwrapwtattunwrapwtattencwtattdecwtattsenswtattextrwtatttruswtattwwtwtattwtwtattutwtattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_0_11111121111111_1( attwrap(wt.1),
                                                                                                                                                                                                                                    attwrap(tem(v2.1)),
                                                                                                                                                                                                                                    attunwrap(wt.1),
                                                                                                                                                                                                                                    attunwrap(tem(v2.1)),
                                                                                                                                                                                                                                    attenc(wt.1),
                                                                                                                                                                                                                                    attenc(tem(v2.1)),
                                                                                                                                                                                                                                    attdec(wt.1),
                                                                                                                                                                                                                                    attdec(tem(v2.1)),
                                                                                                                                                                                                                                    attsens(wt.1),
                                                                                                                                                                                                                                    attsens(tem(v2.1)),
                                                                                                                                                                                                                                    attextr(wt.1),
                                                                                                                                                                                                                                    attextr(tem(v2.1)),
                                                                                                                                                                                                                                    atttrus(wt.1),
                                                                                                                                                                                                                                    atttrus(tem(v2.1)),
                                                                                                                                                                                                                                    attwwt(wt.1),
                                                                                                                                                                                                                                    attwwt(tem(v2.1)),
                                                                                                                                                                                                                                    attwt(wt.1),
                                                                                                                                                                                                                                    attwt(tem(v2.1)),
                                                                                                                                                                                                                                    attut(wt.1),
                                                                                                                                                                                                                                    attut(tem(v2.1))
  )
  ]->
   [ State_111111211111111( h1.1, h2.1, v1.1, v2.1, wt.1, lock.3 ) ]

restriction Restr_ifPermitsattwrapwtattunwrapwtattencwtattdecwtattsenswtattextrwtatttruswtattwwtwtattwtwtattutwtattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_1_11111121111111_1:
  "∀ x #NOW x.1 x.2 x.3 x.4 x.5 x.6 x.7 x.8 x.9 x.10 x.11 x.12 x.13 x.14
     x.15 x.16 x.17 x.18 x.19.
    (Restr_ifPermitsattwrapwtattunwrapwtattencwtattdecwtattsenswtattextrwtatttruswtattwwtwtattwtwtattutwtattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_1_11111121111111_1( x,
                                                                                                                                                                                                                                       x.1,
                                                                                                                                                                                                                                       x.2,
                                                                                                                                                                                                                                       x.3,
                                                                                                                                                                                                                                       x.4,
                                                                                                                                                                                                                                       x.5,
                                                                                                                                                                                                                                       x.6,
                                                                                                                                                                                                                                       x.7,
                                                                                                                                                                                                                                       x.8,
                                                                                                                                                                                                                                       x.9,
                                                                                                                                                                                                                                       x.10,
                                                                                                                                                                                                                                       x.11,
                                                                                                                                                                                                                                       x.12,
                                                                                                                                                                                                                                       x.13,
                                                                                                                                                                                                                                       x.14,
                                                                                                                                                                                                                                       x.15,
                                                                                                                                                                                                                                       x.16,
                                                                                                                                                                                                                                       x.17,
                                                                                                                                                                                                                                       x.18,
                                                                                                                                                                                                                                       x.19
     ) @ #NOW) ⇒
    (¬((((((((((x = x.1) ∧ (x.2 = x.3)) ∧ (x.4 = x.5)) ∧ (x.6 = x.7)) ∧
            (x.8 = x.9)) ∧
           (x.10 = x.11)) ∧
          (x.12 = x.13)) ∧
         (x.14 = x.15)) ∧
        (x.16 = x.17)) ∧
       (x.18 = x.19)))"
  // safety formula

// process: if Permits( attwrap(wt.1), attunwrap(wt.1), attenc(wt.1), attdec(wt.1), attsens(wt.1), attextr(wt.1), atttrus(wt.1), attwwt(wt.1), attwt(wt.1), attut(wt.1), attwrap(tem(v2.1)), attunwrap(tem(v2.1)), attenc(tem(v2.1)), attdec(tem(v2.1)), attsens(tem(v2.1)), attextr(tem(v2.1)), atttrus(tem(v2.1)), attwwt(tem(v2.1)), attwt(tem(v2.1)), attut(tem(v2.1)) )
rule (modulo E) ifPermitsattwrapwtattunwrapwtattencwtattdecwtattsenswtattextrwtatttruswtattwwtwtattwtwtattutwtattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_1_11111121111111[color=#806040,
                                                                                                                                                                                                                                         issapicrule,
                                                                                                                                                                                                                                         role='wrap']:
   [ State_11111121111111( h1.1, h2.1, v1.1, v2.1, wt.1, lock.3 ) ]
  --[
  Restr_ifPermitsattwrapwtattunwrapwtattencwtattdecwtattsenswtattextrwtatttruswtattwwtwtattwtwtattutwtattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_1_11111121111111_1( attwrap(wt.1),
                                                                                                                                                                                                                                    attwrap(tem(v2.1)),
                                                                                                                                                                                                                                    attunwrap(wt.1),
                                                                                                                                                                                                                                    attunwrap(tem(v2.1)),
                                                                                                                                                                                                                                    attenc(wt.1),
                                                                                                                                                                                                                                    attenc(tem(v2.1)),
                                                                                                                                                                                                                                    attdec(wt.1),
                                                                                                                                                                                                                                    attdec(tem(v2.1)),
                                                                                                                                                                                                                                    attsens(wt.1),
                                                                                                                                                                                                                                    attsens(tem(v2.1)),
                                                                                                                                                                                                                                    attextr(wt.1),
                                                                                                                                                                                                                                    attextr(tem(v2.1)),
                                                                                                                                                                                                                                    atttrus(wt.1),
                                                                                                                                                                                                                                    atttrus(tem(v2.1)),
                                                                                                                                                                                                                                    attwwt(wt.1),
                                                                                                                                                                                                                                    attwwt(tem(v2.1)),
                                                                                                                                                                                                                                    attwt(wt.1),
                                                                                                                                                                                                                                    attwt(tem(v2.1)),
                                                                                                                                                                                                                                    attut(wt.1),
                                                                                                                                                                                                                                    attut(tem(v2.1))
  )
  ]->
   [ State_111111211111112( h1.1, h2.1, v1.1, v2.1, wt.1, lock.3 ) ]

// process: event Wrap( key(v1.1), key(v2.1) );
rule (modulo E) eventWrapkeyvkeyv_0_111111211111111[color=#806040,
                                                    issapicrule, role='wrap']:
   [ State_111111211111111( h1.1, h2.1, v1.1, v2.1, wt.1, lock.3 ) ]
  --[ Wrap( key(v1.1), key(v2.1) ) ]->
   [ State_1111112111111111( h1.1, h2.1, v1.1, v2.1, wt.1, lock.3 ) ]

// process: out(senc(key(v2.1), key(v1.1)));
rule (modulo E) outsenckeyvkeyv_0_1111112111111111[color=#806040, issapicrule,
                                                   role='wrap']:
   [ State_1111112111111111( h1.1, h2.1, v1.1, v2.1, wt.1, lock.3 ) ]
  -->
   [
   State_11111121111111111( h1.1, h2.1, v1.1, v2.1, wt.1, lock.3 ),
   Out( senc(key(v2.1), key(v1.1)) )
   ]

// process: unlock 'device';
rule (modulo E) unlockdevice_0_11111121111111111[color=#806040, issapicrule, role='wrap']:
   [ State_11111121111111111( h1.1, h2.1, v1.1, v2.1, wt.1, lock.3 ) ]
  --[ Unlock_3( '3', lock.3, 'device' ), Unlock( '3', lock.3, 'device' )
  ]->
   [ State_111111211111111111( h1.1, h2.1, v1.1, v2.1, wt.1, lock.3 ) ]

// process: 0
rule (modulo E) p_0_111111211111111111[color=#806040,
                                       issapicrule, role='wrap']:
   [ State_111111211111111111( h1.1, h2.1, v1.1, v2.1, wt.1, lock.3 ) ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_111111211111112[color=#806040,
                                    issapicrule, role='wrap']:
   [ State_111111211111112( h1.1, h2.1, v1.1, v2.1, wt.1, lock.3 ) ] --> [ ]

// process: 0
rule (modulo E) p_0_11111121111112[color=#806040,
                                   issapicrule, role='wrap']:
   [ State_11111121111112( h1.1, h2.1, v1.1, v2.1, lock.3 ) ] --> [ ]

// process: 0
rule (modulo E) p_0_1111112111112[color=#806040,
                                  issapicrule, role='wrap']:
   [ State_1111112111112( h1.1, h2.1, v1.1, v2.1, lock.3 ) ] --> [ ]

// process: 0
rule (modulo E) p_0_111111211112[color=#806040, issapicrule,
                                 role='wrap']:
   [ State_111111211112( h1.1, h2.1, v1.1, lock.3 ) ] --> [ ]

// process: 0
rule (modulo E) p_0_11111121112[color=#806040, issapicrule,
                                role='wrap']:
   [ State_11111121112( h1.1, h2.1, lock.3 ) ] --> [ ]

// process: unwrap();
rule (modulo E) unwrap_0_111112[color=#ffffff,
                                issapicrule, role='Process']:
   [ State_111112( ) ] --> [ State_1111121( ) ]

// process: in(<L_h.4, senc(m.3, k.3), atts.2>);
rule (modulo E) inLhsencmkatts_0_1111121[color=#7e8040, issapicrule,
                                         role='unwrap']:
   [ State_1111121( ), In( <L_h.4, senc(m.3, k.3), atts.2> ) ]
  -->
   [ State_11111211( atts.2, k.3, m.3, L_h.4 ) ]

// process: lock 'device';
rule (modulo E) lockdevice_0_11111211[color=#7e8040, issapicrule, role='unwrap']:
   [ State_11111211( atts.2, k.3, m.3, L_h.4 ), Fr( lock.4 ) ]
  --[ Lock_4( '4', lock.4, 'device' ), Lock( '4', lock.4, 'device' ) ]->
   [ State_111112111( atts.2, k.3, m.3, L_h.4, lock.4 ) ]

// process: lookup <'obj', L_h.4> as v.3
rule (modulo E) lookupobjLhasv_0_111112111[color=#7e8040, no_derivcheck, issapicrule,
                                           role='unwrap']:
   [ State_111112111( atts.2, k.3, m.3, L_h.4, lock.4 ) ]
  --[ IsIn( <'obj', L_h.4>, v.3 ) ]->
   [ State_1111121111( atts.2, k.3, m.3, v.3, L_h.4, lock.4 ) ]

// process: lookup <'obj', L_h.4> as v.3
rule (modulo E) lookupobjLhasv_1_111112111[color=#7e8040, no_derivcheck, issapicrule,
                                           role='unwrap']:
   [ State_111112111( atts.2, k.3, m.3, L_h.4, lock.4 ) ]
  --[ IsNotSet( <'obj', L_h.4> ) ]->
   [ State_1111121112( atts.2, k.3, m.3, L_h.4, lock.4 ) ]

restriction Restr_ifCanunwrapattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_0_1111121111_1:
  "∀ x #NOW.
    (Restr_ifCanunwrapattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_0_1111121111_1( x
     ) @ #NOW) ⇒
    (x = 'on')"
  // safety formula

// process: if Can_unwrap( attwrap(tem(v.3)), attunwrap(tem(v.3)), attenc(tem(v.3)), attdec(tem(v.3)), attsens(tem(v.3)), attextr(tem(v.3)), atttrus(tem(v.3)), attwwt(tem(v.3)), attwt(tem(v.3)), attut(tem(v.3)) )
rule (modulo E) ifCanunwrapattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_0_1111121111[color=#7e8040,
                                                                                                                                                  issapicrule,
                                                                                                                                                  role='unwrap']:
   [ State_1111121111( atts.2, k.3, m.3, v.3, L_h.4, lock.4 ) ]
  --[
  Restr_ifCanunwrapattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_0_1111121111_1( attunwrap(tem(v.3))
  )
  ]->
   [ State_11111211111( atts.2, k.3, m.3, v.3, L_h.4, lock.4 ) ]

restriction Restr_ifCanunwrapattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_1_1111121111_1:
  "∀ x #NOW.
    (Restr_ifCanunwrapattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_1_1111121111_1( x
     ) @ #NOW) ⇒
    (¬(x = 'on'))"
  // safety formula

// process: if Can_unwrap( attwrap(tem(v.3)), attunwrap(tem(v.3)), attenc(tem(v.3)), attdec(tem(v.3)), attsens(tem(v.3)), attextr(tem(v.3)), atttrus(tem(v.3)), attwwt(tem(v.3)), attwt(tem(v.3)), attut(tem(v.3)) )
rule (modulo E) ifCanunwrapattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_1_1111121111[color=#7e8040,
                                                                                                                                                  issapicrule,
                                                                                                                                                  role='unwrap']:
   [ State_1111121111( atts.2, k.3, m.3, v.3, L_h.4, lock.4 ) ]
  --[
  Restr_ifCanunwrapattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_1_1111121111_1( attunwrap(tem(v.3))
  )
  ]->
   [ State_11111211112( atts.2, k.3, m.3, v.3, L_h.4, lock.4 ) ]

// process: if key(v.3)=k.3
rule (modulo E) ifkeyvk_0_11111211111[color=#7e8040, issapicrule, role='unwrap']:
   [ State_11111211111( atts.2, k.3, m.3, v.3, L_h.4, lock.4 ) ]
  --[ Pred_Eq( key(v.3), k.3 ) ]->
   [ State_111112111111( atts.2, k.3, m.3, v.3, L_h.4, lock.4 ) ]

// process: if key(v.3)=k.3
rule (modulo E) ifkeyvk_1_11111211111[color=#7e8040, issapicrule, role='unwrap']:
   [ State_11111211111( atts.2, k.3, m.3, v.3, L_h.4, lock.4 ) ]
  --[ Pred_Not_Eq( key(v.3), k.3 ) ]->
   [ State_111112111112( atts.2, k.3, m.3, v.3, L_h.4, lock.4 ) ]

// process: lookup <'F_template', attut(tem(v.3))> as ut.1
rule (modulo E) lookupFtemplateattuttemvasut_0_111112111111[color=#7e8040,
                                                            no_derivcheck, issapicrule, role='unwrap']:
   [ State_111112111111( atts.2, k.3, m.3, v.3, L_h.4, lock.4 ) ]
  --[ IsIn( <'F_template', attut(tem(v.3))>, ut.1 ) ]->
   [ State_1111121111111( ut.1, atts.2, k.3, m.3, v.3, L_h.4, lock.4 ) ]

// process: lookup <'F_template', attut(tem(v.3))> as ut.1
rule (modulo E) lookupFtemplateattuttemvasut_1_111112111111[color=#7e8040,
                                                            no_derivcheck, issapicrule, role='unwrap']:
   [ State_111112111111( atts.2, k.3, m.3, v.3, L_h.4, lock.4 ) ]
  --[ IsNotSet( <'F_template', attut(tem(v.3))> ) ]->
   [ State_1111121111112( atts.2, k.3, m.3, v.3, L_h.4, lock.4 ) ]

restriction Restr_ifPermitsattwraputattunwraputattencutattdecutattsensutattextrutatttrusutattwwtutattwtutattututattwrapattsattunwrapattsattencattsattdecattsattsensattsattextrattsatttrusattsattwwtattsattwtattsattutatts_0_1111121111111_1:
  "∀ x #NOW x.1 x.2 x.3 x.4 x.5 x.6 x.7 x.8 x.9 x.10 x.11 x.12 x.13 x.14
     x.15 x.16 x.17 x.18 x.19.
    (Restr_ifPermitsattwraputattunwraputattencutattdecutattsensutattextrutatttrusutattwwtutattwtutattututattwrapattsattunwrapattsattencattsattdecattsattsensattsattextrattsatttrusattsattwwtattsattwtattsattutatts_0_1111121111111_1( x,
                                                                                                                                                                                                                                      x.1,
                                                                                                                                                                                                                                      x.2,
                                                                                                                                                                                                                                      x.3,
                                                                                                                                                                                                                                      x.4,
                                                                                                                                                                                                                                      x.5,
                                                                                                                                                                                                                                      x.6,
                                                                                                                                                                                                                                      x.7,
                                                                                                                                                                                                                                      x.8,
                                                                                                                                                                                                                                      x.9,
                                                                                                                                                                                                                                      x.10,
                                                                                                                                                                                                                                      x.11,
                                                                                                                                                                                                                                      x.12,
                                                                                                                                                                                                                                      x.13,
                                                                                                                                                                                                                                      x.14,
                                                                                                                                                                                                                                      x.15,
                                                                                                                                                                                                                                      x.16,
                                                                                                                                                                                                                                      x.17,
                                                                                                                                                                                                                                      x.18,
                                                                                                                                                                                                                                      x.19
     ) @ #NOW) ⇒
    ((((((((((x = x.1) ∧ (x.2 = x.3)) ∧ (x.4 = x.5)) ∧ (x.6 = x.7)) ∧
          (x.8 = x.9)) ∧
         (x.10 = x.11)) ∧
        (x.12 = x.13)) ∧
       (x.14 = x.15)) ∧
      (x.16 = x.17)) ∧
     (x.18 = x.19))"
  // safety formula

// process: if Permits( attwrap(ut.1), attunwrap(ut.1), attenc(ut.1), attdec(ut.1), attsens(ut.1), attextr(ut.1), atttrus(ut.1), attwwt(ut.1), attwt(ut.1), attut(ut.1), attwrap(atts.2), attunwrap(atts.2), attenc(atts.2), attdec(atts.2), attsens(atts.2), attextr(atts.2), atttrus(atts.2), attwwt(atts.2), attwt(atts.2), attut(atts.2) )
rule (modulo E) ifPermitsattwraputattunwraputattencutattdecutattsensutattextrutatttrusutattwwtutattwtutattututattwrapattsattunwrapattsattencattsattdecattsattsensattsattextrattsatttrusattsattwwtattsattwtattsattutatts_0_1111121111111[color=#7e8040,
                                                                                                                                                                                                                                        issapicrule,
                                                                                                                                                                                                                                        role='unwrap']:
   [ State_1111121111111( ut.1, atts.2, k.3, m.3, v.3, L_h.4, lock.4 ) ]
  --[
  Restr_ifPermitsattwraputattunwraputattencutattdecutattsensutattextrutatttrusutattwwtutattwtutattututattwrapattsattunwrapattsattencattsattdecattsattsensattsattextrattsatttrusattsattwwtattsattwtattsattutatts_0_1111121111111_1( attwrap(ut.1),
                                                                                                                                                                                                                                   attwrap(atts.2),
                                                                                                                                                                                                                                   attunwrap(ut.1),
                                                                                                                                                                                                                                   attunwrap(atts.2),
                                                                                                                                                                                                                                   attenc(ut.1),
                                                                                                                                                                                                                                   attenc(atts.2),
                                                                                                                                                                                                                                   attdec(ut.1),
                                                                                                                                                                                                                                   attdec(atts.2),
                                                                                                                                                                                                                                   attsens(ut.1),
                                                                                                                                                                                                                                   attsens(atts.2),
                                                                                                                                                                                                                                   attextr(ut.1),
                                                                                                                                                                                                                                   attextr(atts.2),
                                                                                                                                                                                                                                   atttrus(ut.1),
                                                                                                                                                                                                                                   atttrus(atts.2),
                                                                                                                                                                                                                                   attwwt(ut.1),
                                                                                                                                                                                                                                   attwwt(atts.2),
                                                                                                                                                                                                                                   attwt(ut.1),
                                                                                                                                                                                                                                   attwt(atts.2),
                                                                                                                                                                                                                                   attut(ut.1),
                                                                                                                                                                                                                                   attut(atts.2)
  )
  ]->
   [ State_11111211111111( ut.1, atts.2, k.3, m.3, v.3, L_h.4, lock.4 ) ]

restriction Restr_ifPermitsattwraputattunwraputattencutattdecutattsensutattextrutatttrusutattwwtutattwtutattututattwrapattsattunwrapattsattencattsattdecattsattsensattsattextrattsatttrusattsattwwtattsattwtattsattutatts_1_1111121111111_1:
  "∀ x #NOW x.1 x.2 x.3 x.4 x.5 x.6 x.7 x.8 x.9 x.10 x.11 x.12 x.13 x.14
     x.15 x.16 x.17 x.18 x.19.
    (Restr_ifPermitsattwraputattunwraputattencutattdecutattsensutattextrutatttrusutattwwtutattwtutattututattwrapattsattunwrapattsattencattsattdecattsattsensattsattextrattsatttrusattsattwwtattsattwtattsattutatts_1_1111121111111_1( x,
                                                                                                                                                                                                                                      x.1,
                                                                                                                                                                                                                                      x.2,
                                                                                                                                                                                                                                      x.3,
                                                                                                                                                                                                                                      x.4,
                                                                                                                                                                                                                                      x.5,
                                                                                                                                                                                                                                      x.6,
                                                                                                                                                                                                                                      x.7,
                                                                                                                                                                                                                                      x.8,
                                                                                                                                                                                                                                      x.9,
                                                                                                                                                                                                                                      x.10,
                                                                                                                                                                                                                                      x.11,
                                                                                                                                                                                                                                      x.12,
                                                                                                                                                                                                                                      x.13,
                                                                                                                                                                                                                                      x.14,
                                                                                                                                                                                                                                      x.15,
                                                                                                                                                                                                                                      x.16,
                                                                                                                                                                                                                                      x.17,
                                                                                                                                                                                                                                      x.18,
                                                                                                                                                                                                                                      x.19
     ) @ #NOW) ⇒
    (¬((((((((((x = x.1) ∧ (x.2 = x.3)) ∧ (x.4 = x.5)) ∧ (x.6 = x.7)) ∧
            (x.8 = x.9)) ∧
           (x.10 = x.11)) ∧
          (x.12 = x.13)) ∧
         (x.14 = x.15)) ∧
        (x.16 = x.17)) ∧
       (x.18 = x.19)))"
  // safety formula

// process: if Permits( attwrap(ut.1), attunwrap(ut.1), attenc(ut.1), attdec(ut.1), attsens(ut.1), attextr(ut.1), atttrus(ut.1), attwwt(ut.1), attwt(ut.1), attut(ut.1), attwrap(atts.2), attunwrap(atts.2), attenc(atts.2), attdec(atts.2), attsens(atts.2), attextr(atts.2), atttrus(atts.2), attwwt(atts.2), attwt(atts.2), attut(atts.2) )
rule (modulo E) ifPermitsattwraputattunwraputattencutattdecutattsensutattextrutatttrusutattwwtutattwtutattututattwrapattsattunwrapattsattencattsattdecattsattsensattsattextrattsatttrusattsattwwtattsattwtattsattutatts_1_1111121111111[color=#7e8040,
                                                                                                                                                                                                                                        issapicrule,
                                                                                                                                                                                                                                        role='unwrap']:
   [ State_1111121111111( ut.1, atts.2, k.3, m.3, v.3, L_h.4, lock.4 ) ]
  --[
  Restr_ifPermitsattwraputattunwraputattencutattdecutattsensutattextrutatttrusutattwwtutattwtutattututattwrapattsattunwrapattsattencattsattdecattsattsensattsattextrattsatttrusattsattwwtattsattwtattsattutatts_1_1111121111111_1( attwrap(ut.1),
                                                                                                                                                                                                                                   attwrap(atts.2),
                                                                                                                                                                                                                                   attunwrap(ut.1),
                                                                                                                                                                                                                                   attunwrap(atts.2),
                                                                                                                                                                                                                                   attenc(ut.1),
                                                                                                                                                                                                                                   attenc(atts.2),
                                                                                                                                                                                                                                   attdec(ut.1),
                                                                                                                                                                                                                                   attdec(atts.2),
                                                                                                                                                                                                                                   attsens(ut.1),
                                                                                                                                                                                                                                   attsens(atts.2),
                                                                                                                                                                                                                                   attextr(ut.1),
                                                                                                                                                                                                                                   attextr(atts.2),
                                                                                                                                                                                                                                   atttrus(ut.1),
                                                                                                                                                                                                                                   atttrus(atts.2),
                                                                                                                                                                                                                                   attwwt(ut.1),
                                                                                                                                                                                                                                   attwwt(atts.2),
                                                                                                                                                                                                                                   attwt(ut.1),
                                                                                                                                                                                                                                   attwt(atts.2),
                                                                                                                                                                                                                                   attut(ut.1),
                                                                                                                                                                                                                                   attut(atts.2)
  )
  ]->
   [ State_11111211111112( ut.1, atts.2, k.3, m.3, v.3, L_h.4, lock.4 ) ]

// process: new h2.2;
rule (modulo E) newh_0_11111211111111[color=#7e8040,
                                      issapicrule, role='unwrap']:
   [
   State_11111211111111( ut.1, atts.2, k.3, m.3, v.3, L_h.4, lock.4 ),
   Fr( h2.2 )
   ]
  -->
   [
   State_111112111111111( ut.1, atts.2, h2.2, k.3, m.3, v.3, L_h.4, lock.4 )
   ]

// process: insert <'obj', h2.2>,<m.3, atts.2>;
rule (modulo E) insertobjhmatts_0_111112111111111[color=#7e8040, issapicrule,
                                                  role='unwrap']:
   [
   State_111112111111111( ut.1, atts.2, h2.2, k.3, m.3, v.3, L_h.4, lock.4 )
   ]
  --[ Insert( <'obj', h2.2>, <m.3, atts.2> ) ]->
   [
   State_1111121111111111( ut.1, atts.2, h2.2, k.3, m.3, v.3, L_h.4, lock.4
   )
   ]

// process: event Unwrapped( h2.2, m.3, atts.2 );
rule (modulo E) eventUnwrappedhmatts_0_1111121111111111[color=#7e8040,
                                                        issapicrule, role='unwrap']:
   [
   State_1111121111111111( ut.1, atts.2, h2.2, k.3, m.3, v.3, L_h.4, lock.4
   )
   ]
  --[ Unwrapped( h2.2, m.3, atts.2 ) ]->
   [
   State_11111211111111111( ut.1, atts.2, h2.2, k.3, m.3, v.3, L_h.4, lock.4
   )
   ]

// process: event WrapKey( h2.2, m.3, attwrap(atts.2) );
rule (modulo E) eventWrapKeyhmattwrapatts_0_11111211111111111[color=#7e8040,
                                                              issapicrule, role='unwrap']:
   [
   State_11111211111111111( ut.1, atts.2, h2.2, k.3, m.3, v.3, L_h.4, lock.4
   )
   ]
  --[ WrapKey( h2.2, m.3, attwrap(atts.2) ) ]->
   [
   State_111112111111111111( ut.1, atts.2, h2.2, k.3, m.3, v.3, L_h.4,
                             lock.4
   )
   ]

// process: event DecKey( h2.2, m.3, attdec(atts.2) );
rule (modulo E) eventDecKeyhmattdecatts_0_111112111111111111[color=#7e8040,
                                                             issapicrule, role='unwrap']:
   [
   State_111112111111111111( ut.1, atts.2, h2.2, k.3, m.3, v.3, L_h.4,
                             lock.4
   )
   ]
  --[ DecKey( h2.2, m.3, attdec(atts.2) ) ]->
   [
   State_1111121111111111111( ut.1, atts.2, h2.2, k.3, m.3, v.3, L_h.4,
                              lock.4
   )
   ]

// process: event EncKey( h2.2, m.3, attenc(atts.2) );
rule (modulo E) eventEncKeyhmattencatts_0_1111121111111111111[color=#7e8040,
                                                              issapicrule, role='unwrap']:
   [
   State_1111121111111111111( ut.1, atts.2, h2.2, k.3, m.3, v.3, L_h.4,
                              lock.4
   )
   ]
  --[ EncKey( h2.2, m.3, attenc(atts.2) ) ]->
   [
   State_11111211111111111111( ut.1, atts.2, h2.2, k.3, m.3, v.3, L_h.4,
                               lock.4
   )
   ]

// process: event UnwrapKey( h2.2, m.3, attunwrap(atts.2) );
rule (modulo E) eventUnwrapKeyhmattunwrapatts_0_11111211111111111111[color=#7e8040,
                                                                     issapicrule, role='unwrap']:
   [
   State_11111211111111111111( ut.1, atts.2, h2.2, k.3, m.3, v.3, L_h.4,
                               lock.4
   )
   ]
  --[ UnwrapKey( h2.2, m.3, attunwrap(atts.2) ) ]->
   [
   State_111112111111111111111( ut.1, atts.2, h2.2, k.3, m.3, v.3, L_h.4,
                                lock.4
   )
   ]

// process: out(h2.2);
rule (modulo E) outh_0_111112111111111111111[color=#7e8040, issapicrule, role='unwrap']:
   [
   State_111112111111111111111( ut.1, atts.2, h2.2, k.3, m.3, v.3, L_h.4,
                                lock.4
   )
   ]
  -->
   [
   State_1111121111111111111111( ut.1, atts.2, h2.2, k.3, m.3, v.3, L_h.4,
                                 lock.4
   ),
   Out( h2.2 )
   ]

// process: unlock 'device';
rule (modulo E) unlockdevice_0_1111121111111111111111[color=#7e8040, issapicrule, role='unwrap']:
   [
   State_1111121111111111111111( ut.1, atts.2, h2.2, k.3, m.3, v.3, L_h.4,
                                 lock.4
   )
   ]
  --[ Unlock_4( '4', lock.4, 'device' ), Unlock( '4', lock.4, 'device' )
  ]->
   [
   State_11111211111111111111111( ut.1, atts.2, h2.2, k.3, m.3, v.3, L_h.4,
                                  lock.4
   )
   ]

// process: 0
rule (modulo E) p_0_11111211111111111111111[color=#7e8040,
                                            issapicrule, role='unwrap']:
   [
   State_11111211111111111111111( ut.1, atts.2, h2.2, k.3, m.3, v.3, L_h.4,
                                  lock.4
   )
   ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_11111211111112[color=#7e8040,
                                   issapicrule, role='unwrap']:
   [ State_11111211111112( ut.1, atts.2, k.3, m.3, v.3, L_h.4, lock.4 ) ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_1111121111112[color=#7e8040,
                                  issapicrule, role='unwrap']:
   [ State_1111121111112( atts.2, k.3, m.3, v.3, L_h.4, lock.4 ) ] --> [ ]

// process: 0
rule (modulo E) p_0_111112111112[color=#7e8040, issapicrule,
                                 role='unwrap']:
   [ State_111112111112( atts.2, k.3, m.3, v.3, L_h.4, lock.4 ) ] --> [ ]

// process: 0
rule (modulo E) p_0_11111211112[color=#7e8040, issapicrule,
                                role='unwrap']:
   [ State_11111211112( atts.2, k.3, m.3, v.3, L_h.4, lock.4 ) ] --> [ ]

// process: 0
rule (modulo E) p_0_1111121112[color=#7e8040, issapicrule,
                               role='unwrap']:
   [ State_1111121112( atts.2, k.3, m.3, L_h.4, lock.4 ) ] --> [ ]

// process: get_keyvalue();
rule (modulo E) getkeyvalue_0_11112[color=#ffffff, issapicrule, role='Process']:
   [ State_11112( ) ] --> [ State_111121( ) ]

// process: in(L_h.5);
rule (modulo E) inLh_0_111121[color=#805640,
                              issapicrule, role='get_keyvalue']:
   [ State_111121( ), In( L_h.5 ) ] --> [ State_1111211( L_h.5 ) ]

// process: lock 'device';
rule (modulo E) lockdevice_0_1111211[color=#805640, issapicrule, role='get_keyvalue']:
   [ State_1111211( L_h.5 ), Fr( lock.5 ) ]
  --[ Lock_5( '5', lock.5, 'device' ), Lock( '5', lock.5, 'device' ) ]->
   [ State_11112111( L_h.5, lock.5 ) ]

// process: lookup <'obj', L_h.5> as v.4
rule (modulo E) lookupobjLhasv_0_11112111[color=#805640, no_derivcheck, issapicrule,
                                          role='get_keyvalue']:
   [ State_11112111( L_h.5, lock.5 ) ]
  --[ IsIn( <'obj', L_h.5>, v.4 ) ]->
   [ State_111121111( v.4, L_h.5, lock.5 ) ]

// process: lookup <'obj', L_h.5> as v.4
rule (modulo E) lookupobjLhasv_1_11112111[color=#805640, no_derivcheck, issapicrule,
                                          role='get_keyvalue']:
   [ State_11112111( L_h.5, lock.5 ) ]
  --[ IsNotSet( <'obj', L_h.5> ) ]->
   [ State_111121112( L_h.5, lock.5 ) ]

restriction Restr_ifCangetkeyvalueattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_0_111121111_1:
  "∀ x #NOW.
    (Restr_ifCangetkeyvalueattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_0_111121111_1( x
     ) @ #NOW) ⇒
    (x = 'off')"
  // safety formula

// process: if Can_get_keyvalue( attwrap(tem(v.4)), attunwrap(tem(v.4)), attenc(tem(v.4)), attdec(tem(v.4)), attsens(tem(v.4)), attextr(tem(v.4)), atttrus(tem(v.4)), attwwt(tem(v.4)), attwt(tem(v.4)), attut(tem(v.4)) )
rule (modulo E) ifCangetkeyvalueattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_0_111121111[color=#805640,
                                                                                                                                                      issapicrule,
                                                                                                                                                      role='get_keyvalue']:
   [ State_111121111( v.4, L_h.5, lock.5 ) ]
  --[
  Restr_ifCangetkeyvalueattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_0_111121111_1( attsens(tem(v.4))
  )
  ]->
   [ State_1111211111( v.4, L_h.5, lock.5 ) ]

restriction Restr_ifCangetkeyvalueattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_1_111121111_1:
  "∀ x #NOW.
    (Restr_ifCangetkeyvalueattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_1_111121111_1( x
     ) @ #NOW) ⇒
    (¬(x = 'off'))"
  // safety formula

// process: if Can_get_keyvalue( attwrap(tem(v.4)), attunwrap(tem(v.4)), attenc(tem(v.4)), attdec(tem(v.4)), attsens(tem(v.4)), attextr(tem(v.4)), atttrus(tem(v.4)), attwwt(tem(v.4)), attwt(tem(v.4)), attut(tem(v.4)) )
rule (modulo E) ifCangetkeyvalueattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_1_111121111[color=#805640,
                                                                                                                                                      issapicrule,
                                                                                                                                                      role='get_keyvalue']:
   [ State_111121111( v.4, L_h.5, lock.5 ) ]
  --[
  Restr_ifCangetkeyvalueattwraptemvattunwraptemvattenctemvattdectemvattsenstemvattextrtemvatttrustemvattwwttemvattwttemvattuttemv_1_111121111_1( attsens(tem(v.4))
  )
  ]->
   [ State_1111211112( v.4, L_h.5, lock.5 ) ]

// process: event GetKeyValue( key(v.4) );
rule (modulo E) eventGetKeyValuekeyv_0_1111211111[color=#805640, issapicrule,
                                                  role='get_keyvalue']:
   [ State_1111211111( v.4, L_h.5, lock.5 ) ]
  --[ GetKeyValue( key(v.4) ) ]->
   [ State_11112111111( v.4, L_h.5, lock.5 ) ]

// process: out(key(v.4));
rule (modulo E) outkeyv_0_11112111111[color=#805640, issapicrule, role='get_keyvalue']:
   [ State_11112111111( v.4, L_h.5, lock.5 ) ]
  -->
   [ State_111121111111( v.4, L_h.5, lock.5 ), Out( key(v.4) ) ]

// process: unlock 'device';
rule (modulo E) unlockdevice_0_111121111111[color=#805640, issapicrule, role='get_keyvalue']:
   [ State_111121111111( v.4, L_h.5, lock.5 ) ]
  --[ Unlock_5( '5', lock.5, 'device' ), Unlock( '5', lock.5, 'device' )
  ]->
   [ State_1111211111111( v.4, L_h.5, lock.5 ) ]

// process: 0
rule (modulo E) p_0_1111211111111[color=#805640,
                                  issapicrule, role='get_keyvalue']:
   [ State_1111211111111( v.4, L_h.5, lock.5 ) ] --> [ ]

// process: 0
rule (modulo E) p_0_1111211112[color=#805640, issapicrule,
                               role='get_keyvalue']:
   [ State_1111211112( v.4, L_h.5, lock.5 ) ] --> [ ]

// process: 0
rule (modulo E) p_0_111121112[color=#805640, issapicrule,
                              role='get_keyvalue']:
   [ State_111121112( L_h.5, lock.5 ) ] --> [ ]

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

restriction locking_2:
  "∀ p pp l x lp #t1 #t3.
    ((Lock_2( p, l, x ) @ #t1) ∧ (Lock( pp, lp, x ) @ #t3)) ⇒
    ((((#t1 < #t3) ∧
       (∃ #t2.
         (((((Unlock_2( p, l, x ) @ #t2) ∧ (#t1 < #t2)) ∧ (#t2 < #t3)) ∧
           (∀ #t0 pp.1. (Unlock( pp.1, l, x ) @ #t0) ⇒ (#t0 = #t2))) ∧
          (∀ pp.1 lpp #t0.
            (Lock( pp.1, lpp, x ) @ #t0) ⇒
            (((#t0 < #t1) ∨ (#t0 = #t1)) ∨ (#t2 < #t0)))) ∧
         (∀ pp.1 lpp #t0.
           (Unlock( pp.1, lpp, x ) @ #t0) ⇒
           (((#t0 < #t1) ∨ (#t2 < #t0)) ∨ (#t2 = #t0))))) ∨
      (#t3 < #t1)) ∨
     (#t1 = #t3))"

restriction locking_3:
  "∀ p pp l x lp #t1 #t3.
    ((Lock_3( p, l, x ) @ #t1) ∧ (Lock( pp, lp, x ) @ #t3)) ⇒
    ((((#t1 < #t3) ∧
       (∃ #t2.
         (((((Unlock_3( p, l, x ) @ #t2) ∧ (#t1 < #t2)) ∧ (#t2 < #t3)) ∧
           (∀ #t0 pp.1. (Unlock( pp.1, l, x ) @ #t0) ⇒ (#t0 = #t2))) ∧
          (∀ pp.1 lpp #t0.
            (Lock( pp.1, lpp, x ) @ #t0) ⇒
            (((#t0 < #t1) ∨ (#t0 = #t1)) ∨ (#t2 < #t0)))) ∧
         (∀ pp.1 lpp #t0.
           (Unlock( pp.1, lpp, x ) @ #t0) ⇒
           (((#t0 < #t1) ∨ (#t2 < #t0)) ∨ (#t2 = #t0))))) ∨
      (#t3 < #t1)) ∨
     (#t1 = #t3))"

restriction locking_4:
  "∀ p pp l x lp #t1 #t3.
    ((Lock_4( p, l, x ) @ #t1) ∧ (Lock( pp, lp, x ) @ #t3)) ⇒
    ((((#t1 < #t3) ∧
       (∃ #t2.
         (((((Unlock_4( p, l, x ) @ #t2) ∧ (#t1 < #t2)) ∧ (#t2 < #t3)) ∧
           (∀ #t0 pp.1. (Unlock( pp.1, l, x ) @ #t0) ⇒ (#t0 = #t2))) ∧
          (∀ pp.1 lpp #t0.
            (Lock( pp.1, lpp, x ) @ #t0) ⇒
            (((#t0 < #t1) ∨ (#t0 = #t1)) ∨ (#t2 < #t0)))) ∧
         (∀ pp.1 lpp #t0.
           (Unlock( pp.1, lpp, x ) @ #t0) ⇒
           (((#t0 < #t1) ∨ (#t2 < #t0)) ∨ (#t2 = #t0))))) ∨
      (#t3 < #t1)) ∨
     (#t1 = #t3))"

restriction locking_5:
  "∀ p pp l x lp #t1 #t3.
    ((Lock_5( p, l, x ) @ #t1) ∧ (Lock( pp, lp, x ) @ #t3)) ⇒
    ((((#t1 < #t3) ∧
       (∃ #t2.
         (((((Unlock_5( p, l, x ) @ #t2) ∧ (#t1 < #t2)) ∧ (#t2 < #t3)) ∧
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

#tamarin_dylean PKCS11TemplatePolicy.deep as PKCS11TemplatePolicy.Model
namespace PKCS11TemplatePolicy.Model
#tamarin_model_correspondence
#tamarin_model_lemmas PKCS11TemplatePolicy.deep
end PKCS11TemplatePolicy.Model
