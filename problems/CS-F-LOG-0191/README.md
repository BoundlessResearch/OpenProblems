# Reverse-Mathematical Strength of Prime Uniqueness in Second-Order Arithmetic

## Question

In second-order arithmetic, countable complete first-order theories $T$ (in a computable language) and countable models $\mathcal{A}, \mathcal{B} \models T$ are coded via their complete elementary diagrams. A model $\mathcal{A} \models T$ is **prime** if it elementarily embeds into every countable model $\mathcal{M} \models T$. Classical model theory establishes **Prime Uniqueness**: any two prime models $\mathcal{A}$ and $\mathcal{B}$ of a complete theory $T$ are isomorphic ($\mathcal{A} \cong \mathcal{B}$).

What is the exact reverse-mathematical strength of **Prime Uniqueness**? In particular, as explicitly asked by Cholak and McCoy (`arXiv:1412.5976v5`, Section 3):
1. Does **Prime Uniqueness** hold in $\mathsf{RCA}_0$?
2. Does **Prime Uniqueness** hold in $\mathsf{WKL}_0$ (or, semantically, in every Scott set)?

In the arXiv abstract of `arXiv:1412.5976v5`, Cholak and McCoy write verbatim: *"The reserve mathematical strength of \"Prime Uniqueness\" remains open."* In Section 3 (*Implications in Reverse Mathematics*, `Question`), they pose explicitly: *"Does Prime Uniqueness hold in $\text{RCA}_0$? in $\text{WKL}_0$? What is the reverse mathematics strength of Prime Uniqueness?"*

## Known

- **Classical reverse mathematics of prime and atomic models**: Hirschfeldt, Shore, and Slaman (*Trans. Amer. Math. Soc.* 361(11), 2009, 5805–5837) proved that $(\text{Prime} \Rightarrow \text{Atomic})$ is provable in $\mathsf{RCA}_0$, whereas both $(\text{Atomic} \Rightarrow \text{Prime})$ and **Atomic Uniqueness** (any two countable atomic models of a complete theory are isomorphic) are equivalent to $\mathsf{ACA}_0$ over $\mathsf{RCA}_0$. Since the standard classical proof of Prime Uniqueness uses Atomic Uniqueness, those reversals do not determine the strength of Prime Uniqueness itself.
- **Effective Prime Uniqueness and topped models**: Cholak and McCoy (`arXiv:1412.5976v5`, *Proc. Amer. Math. Soc.* 145(12), 2017, 5363–5379, Theorem 8 & Corollary 9) proved that if $T$ is a decidable theory and $\mathcal{A} \models T$ is an *effectively prime* decidable model (meaning $\mathcal{A}$ computably embeds into every decidable model of $T$), then $\mathcal{A}$ is *effectively atomic* (hence two effectively prime decidable models are computably isomorphic). Relativizing their finite-injury construction shows that $\text{Effectively Prime} \Rightarrow \text{Effectively Atomic}$—and hence **Prime Uniqueness**—holds in $\mathrm{REC}$ and in every **topped** model of $\mathsf{RCA}_0$ (models whose second-order part has a largest Turing degree; Corollary 16 / `rca_topped`).
- **Simple theories and Scott sets**: When the $1$-types of $T$ determine all $n$-types, Myhill's Isomorphism Theorem produces an isomorphism directly from the two elementary embeddings. By contrast, an observation of David Belanger shows that $(\text{Effectively Prime} \Rightarrow \text{Effectively Atomic})$ fails in some Scott sets (models of $\mathsf{WKL}_0$), leaving open whether Prime Uniqueness itself can fail in a Scott set or over $\mathsf{RCA}_0$ / $\mathsf{WKL}_0$.
- **Related computable/Weihrauch investigations**: Subsequent work on countable/effective model theory, such as Bazhenov, Fiori-Carones, and Marchuk (*Lobachevskii J. Math.* 46(12), 2025, analyzing Weihrauch degrees of finding elementary embeddings for prime and saturated models), leaves the reverse-mathematical strength of Prime Uniqueness unresolved.

In the primary source ([arXiv:1412.5976](https://arxiv.org/abs/1412.5976)), the authors state verbatim: "Assuming the obvious definitions (see paper) we show the a decidable model that is effectively prime is also effectively atomic."

## Sources

- Peter Cholak and Charlie McCoy, "Effective Prime Uniqueness", *Proc. Amer. Math. Soc.* **145**(12) (2017), 5363–5379; [`arXiv:1412.5976v5`](https://arxiv.org/abs/1412.5976) (Abstract and Section 3).
- David R. Belanger, "Reverse mathematics of first-order theories with finitely many models", *J. Symb. Log.* **79**(3) (2014), 955–984; [Cambridge Core](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/reverse-mathematics-of-firstorder-theories-with-finitely-many-models/D15AF80FC56E4E6BC3B632616FE93E2A).
