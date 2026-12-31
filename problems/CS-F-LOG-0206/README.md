# Elementary-Time Complexity of Validity and Satisfiability for Expanding-Domain Intuitionistic Temporal Logic ITLe

## Question

Consider the intuitionistic linear-time temporal logic $\mathsf{ITL}^e$ in the propositional temporal language
$$\varphi, \psi ::= p \mid \bot \mid \varphi \wedge \psi \mid \varphi \vee \psi \mid \varphi \to \psi \mid \bigcirc\varphi \mid \Diamond\varphi \mid \Box\varphi$$
interpreted over **intuitionistic dynamic models** $(W, \le, S, V)$, where $(W, \le)$ is a non-empty partial order, $S \colon W \to W$ satisfies the *forward confluence* condition $w \le v \implies S(w) \le S(v)$, and $V \colon W \to \mathcal{P}(\mathrm{Var})$ satisfies monotonicity $w \le v \implies V(w) \subseteq V(v)$. Satisfaction $\mathcal{M}, w \models \varphi$ evaluates intuitionistic implication over all $\ge$-successors $v \ge w$ and evaluates $\bigcirc$, $\Diamond$, $\Box$ along the $S$-orbit $(S^k(w))_{k \in \mathbb{N}}$.

Are the **validity** and **satisfiability** problems for $\mathsf{ITL}^e$ decidable in **elementary time**—that is, in $\mathrm{DTIME}(\mathrm{tower}_k(n))$ for some fixed constant tower height $k \in \mathbb{N}$?

## Known

From the source abstract (arXiv:1704.02847):

> "We introduce the logic $\sf ITL^e$, an intuitionistic temporal logic based on structures $(W,\preccurlyeq,S)$, where $\preccurlyeq$ is used to interpret intuitionistic implication and $S$ is a $\preccurlyeq$-monotone function used to interpret temporal modalities."


- Boudou, Diéguez, and Fernández-Duque (*A Decidable Intuitionistic Temporal Logic*, `arXiv:1704.02847v1`, April 2017) introduced $\mathsf{ITL}^e$ by dropping backward confluence from persistent frames ($\mathsf{ITL}^p$) and proved a strong finite model property (`Theorem ThmFMP`), establishing decidability of both validity and satisfiability.
- Their computable model-size bound $B(|\varphi|)$ obtained via Kruskal-style combinatorial arguments yields a **non-elementary** decision procedure. In Section 7 (*Conclusion*), they state that the most pressing open question is whether validity and satisfiability can be decided faster—for example, by trimming the finite model to obtain an elementarily bounded one.
- Because $\mathsf{ITL}^e$ is conservative over intuitionistic propositional logic, both validity and satisfiability are at least $\mathsf{PSpace}$-hard, so polynomial model bounds are not expected (`arXiv:1704.02847v1`, Section 7).
- Follow-up work—including Boudou, Diéguez, Fernández-Duque, and Kremer (`arXiv:1912.12895v2`, 2019/2021) and Cabalar, Diéguez, Fernández-Duque, Laferrière, Schaub, and Stéphan (`arXiv:2603.14692v1`, March 2026)—continues to treat the elementary-time complexity of $\mathsf{ITL}^e$ as open.
- Distinct companion open question from the same paper (`arXiv:1704.02847v1`, Section 7): finding a sound and complete finite schematic axiomatization for $\mathsf{ITL}^e$, whereas this entry asks for the elementary-time complexity of deciding validity and satisfiability.

## Sources

- Joseph Boudou, Martín Diéguez, and David Fernández-Duque (2017), *A Decidable Intuitionistic Temporal Logic* ([arXiv:1704.02847v1](https://arxiv.org/abs/1704.02847)), Section 2 and Section 7.
- Joseph Boudou, Martín Diéguez, David Fernández-Duque, and Philip Kremer (2019 / 2021), *Exploring the Jungle of Intuitionistic Temporal Logics* ([arXiv:1912.12895v2](https://arxiv.org/abs/1912.12895)).
- Pedro Cabalar, Martín Diéguez, David Fernández-Duque, François Laferrière, Torsten Schaub, and Igor Stéphan (2026), *Applications of Intuitionistic Temporal Logic to Temporal Answer Set Programming* ([arXiv:2603.14692v1](https://arxiv.org/abs/2603.14692)).
