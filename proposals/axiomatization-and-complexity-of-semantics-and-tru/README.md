# Axiomatization and Complexity of Semantics and Truth for Epistemic Gossip Logic L_ck

## Question

For the epistemic gossip logic $\mathcal{L}_{ck}$—which extends propositional secret atoms $F_a B$ and Boolean connectives with individual knowledge $K_a \varphi$ and group common knowledge $C_G \varphi$ interpreted over finite call sequences—what is a sound and complete axiomatization of $\mathcal{L}_{ck}$, and what is the computational complexity of its semantics (model checking $c \models \varphi$) and truth (validity $\models \varphi$)?

## Known

- In *Open Problems in a Logic of Gossip* (`arXiv:1907.09097v1`, Section 5, Problem 4), Apt and Wojtczak introduce $\mathcal{L}_{ck}$ by adding group common knowledge operators $C_G$ (defined via the transitive closure of agents' call-sequence indistinguishability relations for $a \in G$) to the epistemic gossip language $\mathcal{L}$ (`Problem 4`: "Find an axiomatization of $\mathcal{L}_{ck}$. Determine the complexity of the semantics and of truth in the language of $\mathcal{L}_{ck}$.").
- Even for the elementary sublanguage of formulas of the form $C_G \phi$ with propositional $\phi$, Apt and Wojtczak (2017, 2019) note that general axiomatizability and decidability/complexity remain unknown.
- Problems 2 and 3 from the same paper (`arXiv:1907.09097v1`, concerning the base epistemic gossip logic $\mathcal{L}$ without $C_G$ and the dynamic language $\mathcal{L}_d$) were resolved by van Ditmarsch, van der Hoek, and Kuijer (*The logic of gossiping*, *Artificial Intelligence* 286, 2020 / `hal-03014091`, Theorem 3.20), who gave complete axiomatizations and decidable model checking, validity, and tree-validity for all $18$ gossip call types without $C_G$, while explicitly noting that their language cannot express common knowledge $C_G$.
- Subsequent work on weak nested epistemic gossip $\mathcal{L}_{wn}$ (`arXiv:1707.08734`), super-expert distributed protocols (`arXiv:2011.13203v3`), and PSPACE verification of gossip protocols under arbitrary $\mathcal{L}$ guards (Apt and Wojtczak, December 2026) likewise excludes the common-knowledge operator $C_G$, leaving Problem 4 open.

## Sources

- Krzysztof R. Apt and Dominik Wojtczak (2019), *Open Problems in a Logic of Gossip*, Proceedings of TARK 2019 ([arXiv:1907.09097v1](https://arxiv.org/abs/1907.09097)), Section 5, Problem 4.
- Hans van Ditmarsch, Wiebe van der Hoek, and Louwe B. Kuijer (2020), *The logic of gossiping*, Artificial Intelligence 286:103306 ([hal-03014091](https://hal.science/hal-03014091)).
- Hans van Ditmarsch, Ioannis Kokkinis, and Anders Stockmarr (2021), *Everyone knows that everyone knows: gossip protocols for super experts* ([arXiv:2011.13203v3](https://arxiv.org/abs/2011.13203)).
