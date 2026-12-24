# AES-GCM GHASH record authentication

Can a sender restart a sequence number at zero and still protect the records sent before the restart? [Ghash.spthy](Ghash.spthy) models the two TLS 1.3 sending directions, key updates and authenticated decryption of a one-block record. The adversary can request encryption of chosen plaintexts and reveal a current traffic secret at either endpoint. For each direction Lean relates secrecy of old records to when the sender and receiver erase their own copies. The receiver derives each nonce from its own sequence number. Lean proves that it accepts records in order and processes a KeyUpdate under the old key before accepting a record under the new key. We also let the adversary obtain tags for chosen headers and ciphertexts at the next counter value. This rule extends the TLS interface. A fourth send rule, `Repeat`, leaves the counter alone and authenticates a second chosen record at the nonce the next send will use. On that reuse Lean exhibits the structural half of Joux's forbidden attack: the XOR of three tags taken at one nonce is the tag the receiver computes for the XOR of the three ciphertexts, which no sender authenticated.

[McGrew and Viega’s GCM in NIST SP 800-38D, Algorithms 2, 4 and 5](https://nvlpubs.nist.gov/nistpubs/legacy/sp/nistspecialpublication800-38d.pdf#page=20) gives the GHASH recurrence and tag mask. [Rescorla, RFC 9846 §5.3](https://www.rfc-editor.org/rfc/rfc9846.html#section-5.3) specifies the record nonce and separate read and write counters. [Section 4.7.3](https://www.rfc-editor.org/rfc/rfc9846.html#section-4.7.3) specifies the order of the key changes. [Sections 7.2–7.3](https://www.rfc-editor.org/rfc/rfc9846.html#section-7.2) give the update and key derivation rules. [Appendix F.2](https://www.rfc-editor.org/rfc/rfc9846.html#appendix-F.2) describes order protection, non-replayability and forward secrecy after a key change. [Section 8 and Appendix A](https://nvlpubs.nist.gov/nistpubs/legacy/sp/nistspecialpublication800-38d.pdf#page=26) state the nonce uniqueness requirement and the forgery that follows from a repeated nonce, after Joux, Reference [5]. [Böck, Zauner, Devlin, Somorovsky and Jovanovic, WOOT 2016 §3.1](https://eprint.iacr.org/2016/475) found 184 HTTPS servers repeating a nonce and recovered the authentication key by factoring a tag difference.

## Closest symbolic models

The [TLS 1.3 Tamarin project](https://github.com/tls13tamarin/TLS13Tamarin) studies the handshake. We assume it has installed both application traffic secrets. The [symbolic AEAD models](https://www.alexanderdax.org/assets/AEAD/AEAD.pdf#page=1) describe authenticated encryption at its interface. Here GHASH multiplication distributes over XOR, so the sender and receiver can compute the tag in different orders.

[Lean proof](../../proofs/NewModels/AES_GCM_GHASH/Proof.lean) · [Threat model and results](../../results/new-models/AES-GCM-GHASH/report.md) · [Check record](../../results/new-models/AES-GCM-GHASH/check.txt)

## Recheck

[Ghash.spthy](Ghash.spthy) declares all seven equations, including associativity and commutativity of `fieldXor`. [Proof.lean](../../proofs/NewModels/AES_GCM_GHASH/Proof.lean) embeds the complete theory verbatim. Neither file needs any external `.splib` files or preprocessor flags.

From the [proof collection root](../../README.md), run

```sh
./setup.sh
cd proofs
lake build NewModels.AES_GCM_GHASH.Proof
```

Lean checks 13 `all-traces` lemmas and five `exists-trace` lemmas directly in the trace semantics. [check.txt](../../results/new-models/AES-GCM-GHASH/check.txt) lists the theorem for each lemma, the four expected warnings about non-subterm-convergent equations (D143), and the axioms used by the proofs.
