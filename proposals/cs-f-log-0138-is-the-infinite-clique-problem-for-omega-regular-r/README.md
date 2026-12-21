# Is the infinite clique problem for $\omega$-regular relations decidable?

## Question

A synchronous (length-preserving) $\omega$-regular binary relation $R\subseteq(\Sigma^\omega)^2$ is recognized by a nondeterministic Büchi automaton reading pairs of letters $(u_i,v_i)\in\Sigma\times\Sigma$ in lock-step. The infinite clique problem asks, given such an automaton, whether there is an infinite set $S\subseteq\Sigma^\omega$ with $(u,v)\in R$ for all distinct $u,v\in S$ (the Ramsey quantifier $\exists^{\mathrm{ram}}x,y.\,R(x,y)$ over the $\omega$-automatic structure). Is this problem decidable?

## Known

Bergsträßer (Ramsey Quantifiers in First-Order Logic: Complexity and Applications to Verification, PhD thesis, RPTU Kaiserslautern-Landau, 2024, p. 22) states: “Decidability of the infinite clique problem for $\omega$-regular relations is a longstanding open problem [Kus10]” (citing Dietrich Kuske, Is Ramsey's Theorem $\omega$-Automatic?, STACS 2010). Over finite words the problem for automatic relations is $\mathsf{NL}$-complete (Rubin 2008; Kuske–Lohrey 2010; Bergsträßer–Ganardi–Zetzsche 2023); over finite trees it is $\mathsf{EXPTIME}$-complete (Kartzow 2011); for $\omega$-regular co-equivalence relations it is $\mathsf{NL}$-complete (Bergsträßer–Ganardi–Zetzsche 2023). For arbitrary synchronous $\omega$-regular relations decidability remains open (December 2026). CS-F-LOG-0020 (target discounted-sum) and the Büchi cluster are different problems. The Lean statement uses a synchronous Büchi automaton and requires both ordered pairs $(f\,i,f\,j)$ to be accepted (symmetric clique).

## Sources

- [Ramsey Quantifiers in First-Order Logic: Complexity and Applications to Verification (PhD thesis, RPTU, 2024)](https://kluedo.ub.rptu.de/files/9049/PhD-Thesis-Pascal-Bergstraesser.pdf)
