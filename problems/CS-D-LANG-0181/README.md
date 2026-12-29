# Is typed $\beta\eta$-convertibility for the simply typed $\lambda$-calculus with sums and the empty type in $\mathsf{TOWER}$?

## Question

Consider the simply typed $\lambda$-calculus with base types, arrows, binary sums and the empty type, with typed $\beta\eta$-conversion: $\beta$ and $\eta$ for arrows, $\beta$ for sums, the extensional $\eta$ rule for sums $f[s/x]\equiv\mathsf{case}\ s\ (y.\,f[\mathsf{inl}\,y/x])\ (z.\,f[\mathsf{inr}\,z/x])$, and $\eta$ for the empty type ($f[e/x]\equiv\mathsf{abort}\ e$ for $e:0$). Given a context $\Gamma$, terms $t,u$ and a type $A$, is deciding $\Gamma\vdash t\equiv u:A$ in $\mathsf{TOWER}$, i.e. in deterministic time $2\uparrow\uparrow f(n)$ for some elementary $f$?

## Known

Nguyên (Simply typed convertibility is TOWER-complete even for safe lambda-terms, LMCS 20(3:21), 2024, arXiv:2305.12601v4), §1.4: "decidability of βη-convertibility for a simply typed λ-calculus with sums and the empty type, using typed conversion rules, has only been proved relatively recently [Sch17]. As future work, it could be interesting to know whether this problem is still in Tower." Scherer (Deciding equivalence with sums and the empty type, POPL 2017, arXiv:1610.01213) proved decidability via saturated focused normal forms and showed that the equivalence coincides with contextual equivalence; no complexity bound is given. $\mathsf{TOWER}$-hardness is inherited from the sum-free fragment (Statman; Nguyên shows completeness even for safe terms), so the question is the upper bound. Related but different: CS-D-LANG-0100 (type isomorphism in the free bicartesian closed category). Re-checked in December 2026: arXiv searches with several phrasings (including title searches), a web search, and the OpenAI and Valency bulk-claim lists found no resolution or claim.

## Sources

- [Simply typed convertibility is TOWER-complete even for safe lambda-terms](https://arxiv.org/abs/2305.12601)
- [Deciding equivalence with sums and the empty type](https://arxiv.org/abs/1610.01213)
