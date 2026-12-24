import External.usenix23_spdm_preshared_pk_auth.preshared_pk_auth.Variants.Auth_Sanity.ExchangeLaws

namespace spdm_pk_auth.Exchange
open Tamarin.Semantics GroundExecution

abbrev V := Value sourceTheory.sig

def finalTag : V := .app "pair" [m72,m227] (by decide)
def transcript : V := .app "union" [m228,finalTag] (by decide)
def derived : V := .app "hkdf" [m174,m0,.pub "derived"] (by decide)
def master : V := .app "hmac" [derived,.pub "0_filled"] (by decide)
def initMaster : V := .app "hkdf" [master,transcript,.pub "init_app_data"] (by decide)
def respMaster : V := .app "hkdf" [master,transcript,.pub "resp_app_data"] (by decide)
def key (v : V) : V := .app "hkdf" [v,m0,.pub "key"] (by change sourceTheory.sig.hasSym "hkdf" 3 = true; decide)

def initNames := [("kuid",139),("tid",44),("sid",83),("oidI",32),("oidR",38)]
def respNames := [("kuid",133),("tid",56),("sid",66),("oidI",32),("oidR",38)]
def dataKeys (own partner : V) (enc := "encrypt_key") (dec := "decrypt_key") :=
  [("bindSid",m187),("version",m0),("own_master_secret",own),("partner_master_secret",partner),
    (enc,key own),(dec,key partner)]

def cipher : V := .app "senc" [.fresh 150,key initMaster] (by decide)
def delivery : Steps :=
  [fresh sourceTheory 150,
   GroundBindings.protocolStep sourceTheory 20 (by decide) {
     fresh := ("payload",150)::initNames
     messages := ("role",.pub "Init")::dataKeys initMaster respMaster },
   observe sourceTheory cipher,send sourceTheory cipher,
   GroundBindings.protocolStep sourceTheory 21 (by decide) {
     fresh := respNames
     messages := ("role",.pub "Resp")::("payload",.fresh 150)::dataKeys respMaster initMaster }]

def updated : V := .app "hkdf" [initMaster,m0,.pub "binstr"] (by decide)
def verifyKey : V := .app "pair" [m0,.pub "VerifyNewKey"] (by decide)
def updateMessage : V := .app "pair" [.pub "Key_Update",verifyKey] (by decide)
def updateCipher : V := .app "senc" [updateMessage,key updated] (by decide)
def rotation : Steps :=
  [fresh sourceTheory 150,
   GroundBindings.protocolStep sourceTheory 22 (by decide) {
     fresh := ("newkuid",150)::initNames
     messages := dataKeys initMaster respMaster "enc_key" "dec_key" },
   observe sourceTheory updateCipher,send sourceTheory updateCipher,
   fresh sourceTheory 151,
   GroundBindings.protocolStep sourceTheory 23 (by decide) {
     fresh := ("newkuid",151)::respNames
     messages := dataKeys respMaster initMaster "enc_key" "dec_key" }]

def endCipher : V := .app "senc" [.pub "END_SESSION",key initMaster] (by decide)
def closing : Steps :=
  [fresh sourceTheory 150,
   GroundBindings.protocolStep sourceTheory 28 (by decide) {
     fresh := ("payload",150)::initNames
     messages := dataKeys initMaster respMaster },
   observe sourceTheory endCipher,send sourceTheory endCipher,
   GroundBindings.protocolStep sourceTheory 29 (by decide) {
     fresh := respNames
     messages := ("cipher",endCipher)::dataKeys respMaster initMaster },
   fresh sourceTheory 151,
   GroundBindings.protocolStep sourceTheory 30 (by decide) {
     fresh := ("payload",151)::initNames
     messages := dataKeys initMaster respMaster }]

end spdm_pk_auth.Exchange
