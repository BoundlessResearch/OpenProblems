# Is there a human-computable authentication protocol that is secure against eavesdroppers who see many transcripts (the Hopper-Blum problem)?

## Question

Is there a many-time-secure authentication protocol, with a shared secret key, that a human can run using only mental computation or paper and pencil, such that an eavesdropper who sees polynomially many transcripts still cannot impersonate the prover except with negligible probability?

## Known

Vaikuntanathan's MIT 6.5610 Lecture 24 (Open Questions), p. 5-6, states: "The question, which I suspect Manuel Blum first posed, is whether it is possible to construct an authentication scheme that a human can implement with paper and pencil." It adds that a PRF would give such a scheme, so an equivalent question is whether a (possibly weak) PRF computable by a human exists, and that one cannot talk about human-computable one-way functions without a good model of human computation. Hopper and Blum (Secure Human Identification Protocols, ASIACRYPT 2001) gave a protocol based on the learning parities with noise (LPN) assumption: the shared secret is $k\in\mathbb Z_2^n$ (the notes suggest $n\approx4096$), the challenge is a random $r\in\mathbb Z_2^n$, the response is $\langle k,r\rangle+e$ with $e$ a bit equal to $1$ with probability $1/10$, and the verifier accepts a prover who is correct in at least $80\%$ of $1000$ rounds. The notes ask: "Is this protocol really human computable? What would a better protocol look like? And what does it mean for a function to be human computable or not?" Hopper and Blum themselves formalise human-executable protocols only through $(\alpha,\beta,\tau)$ parameters and their protocols are too slow for practical human use; Juels and Weis (HB+, CRYPTO 2005) address active adversaries for devices, not humans. Related site entries: CS-C-CRYP-0005 (one-way functions versus permutations) is a different question. No source supplies a formal model of human computation, so the question is crisp only once such a model is fixed, for example a step bound on mental operations. Searches of arXiv (titles and abstracts, December 2026) and the web found no resolution.

## Sources

- [MIT 6.5610 Applied Cryptography, Lecture 24: Open questions (V. Vaikuntanathan)](https://65610.csail.mit.edu/2024/lec/l24-open.pdf)
- [Secure Human Identification Protocols (Hopper, Blum), ASIACRYPT 2001](https://www.iacr.org/archive/asiacrypt2001/22480052.pdf)
- [Authenticating Pervasive Devices with Human Protocols (Juels, Weis), CRYPTO 2005](https://www.arijuels.com/wp-content/uploads/2013/09/JW05.pdf)
