# Linear-Preprocessing Constant-Delay Enumeration for a Figure 4 Conjunctive Query under Binary Inclusion TGDs

## Question

Consider the concrete 9-atom full conjunctive query over nine binary relation symbols $R_1, R_2, S_1, S_2, P_1, P_2, T_1, T_2, T_3$:
$$q(x_1, \dots, x_9) \leftarrow R_1(x_1, x_2) \land R_2(x_1, x_3) \land S_1(x_4, x_2) \land S_2(x_4, x_3) \land P_1(x_6, x_2) \land P_2(x_7, x_3) \land T_1(x_8, x_2) \land T_2(x_9, x_3) \land T_3(x_5, x_3),$$
together with the set $\mathcal{T}$ of eight binary relation-inclusion TGDs depicted in Figure 4 of Carmeli, Lutz, and Przybyłko (`arXiv:2603.18709v1`):
$$S_1 \subseteq R_1, \quad S_2 \subseteq R_2, \quad S_1 \subseteq P_1, \quad S_2 \subseteq P_2, \quad T_1 \subseteq S_1, \quad T_1 \subseteq S_2, \quad R_1 \subseteq T_2, \quad R_1 \subseteq T_3.$$
Given an input database $D$ satisfying all TGDs in $\mathcal{T}$, does there exist a RAM enumeration algorithm outputting all distinct tuples of $q(D)$ with $O(|D|)$ preprocessing time and $O(1)$ delay between consecutive answers?

## Known

From the source abstract (arXiv:2603.18709):

> "We study the limits of linear time evaluation of conjunctive queries under constraints expressed as tuple-generating dependencies (TGDs), across several modes of query evaluation: single-testing, all-testing, counting, lexicographic direct access, and enumeration."


- Carmeli, Lutz, and Przybyłko (`arXiv:2603.18709v1`, Mar 2026) introduce the tagging technique to lift CQs-without-constraints dichotomies (single-testing, all-testing, counting, lexicographic direct access) to tagging-friendly classes of TGDs, and prove enumeration dichotomies for restricted settings (arity at most two, or unary-head TGDs).
- They identify the query $q$ and TGDs $\mathcal{T}$ of Figure 4 as the composition of two hard queries: removing $\{T_i\}$ yields a hard self-join-emulating instance (`Example ex-enum-hard-utd`) and removing $\{P_i\}$ yields a complementary hard instance, while the enumeration complexity of the combined Figure 4 instance remains open.

## Sources

- Nofar Carmeli, Carsten Lutz, and Marcin Przybyłko, "Let's Play Tag: Linear Time Evaluation of Conjunctive Queries under TGD Constraints", [arXiv:2603.18709v1](https://arxiv.org/abs/2603.18709), Mar 2026, Section 4 (Figure 4).
