# Axiomatization and Complexity of Semantics and Truth for Epistemic Gossip Logic L_ck

## Question

For the epistemic gossip logic $\mathcal{L}_{ck}$—which extends propositional secret atoms $F_a B$ and Boolean connectives with individual knowledge $K_a \varphi$ and group common knowledge $C_G \varphi$ interpreted over finite call sequences—what is a sound and complete axiomatization of $\mathcal{L}_{ck}$, and what is the computational complexity of its semantics (model checking $c \models \varphi$) and truth (validity $\models \varphi$)?

## Known

- In *Open Problems in a Logic of Gossips* (`arXiv:1907.09097v1`, Section 5, Problem 4), Apt and Wojtczak introduce $\mathcal{L}_{ck}$ by adding group common knowledge operators $C_G$ (defined via the transitive closure of agents' call-sequence indistinguishability relations for $a \in G$) to the epistemic gossip language $\mathcal{L}$ (`Problem 4`: *"Find an axiomatization of $\mathcal{L}_{ck}$. Determine the complexity of the semantics and of truth in the language of $\mathcal{L}_{ck}$."*).
- Earlier, Apt and Wojtczak (*Common Knowledge in a Logic of Gossips*, `arXiv:1707.08734`) introduced and studied the non-nested common-knowledge fragment of $\mathcal{L}_{ck}$, noting that general axiomatizability and decidability/complexity for the full language $\mathcal{L}_{ck}$ remain open.
- In `arXiv:1907.09097v1`, Problem 3 asks whether $C_G \varphi \leftrightarrow K^t \varphi$ holds in $\mathcal{L}_{ck}$ (also open). For the base epistemic gossip logic $\mathcal{L}$ without $C_G$, van Ditmarsch, van der Hoek, and Kuijer (*The logic of gossiping*, *Artificial Intelligence* 286, 2020 / `hal-03014091`, Theorem 3.20) established decidability of model checking and gave complete axiomatizations for gossip call types without $C_G$, while noting that their language does not include common knowledge $C_G$.
- Subsequent work on super-expert distributed gossip protocols by Hans van Ditmarsch, Malvin Gattinger, and Rahim Ramezanian (*Everyone Knows that Everyone Knows: Gossip Protocols for Super Experts*, `arXiv:2011.13203v3`, v1 Nov 2020 / v3 Dec 2022, *Studia Logica* 2023, `doi:10.1007/s11225-022-10032-3`) likewise leaves Problem 4 (axiomatization and complexity of semantics and truth for $\mathcal{L}_{ck}$) open.

## Sources

- Krzysztof R. Apt and Dominik Wojtczak (2019), *Open Problems in a Logic of Gossips*, Proceedings of TARK 2019 ([arXiv:1907.09097v1](https://arxiv.org/abs/1907.09097)), Section 5, Problem 4.
- Krzysztof R. Apt and Dominik Wojtczak (2017), *Common Knowledge in a Logic of Gossips* ([arXiv:1707.08734](https://arxiv.org/abs/1707.08734)).
- Hans van Ditmarsch, Wiebe van der Hoek, and Louwe B. Kuijer (2020), *The logic of gossiping*, Artificial Intelligence 286:103306 ([hal-03014091](https://hal.science/hal-03014091)).
- Hans van Ditmarsch, Malvin Gattinger, and Rahim Ramezanian (2020/2022/2023), *Everyone Knows that Everyone Knows: Gossip Protocols for Super Experts*, *Studia Logica* 2023, `doi:10.1007/s11225-022-10032-3` ([arXiv:2011.13203v3](https://arxiv.org/abs/2011.13203)).
