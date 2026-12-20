# Is $R_0^{\mathrm{pub}}(F)=\Omega(\sqrt{D(F)})$: is deterministic communication at most quadratic in public-coin zero-error communication?

## Question

For a Boolean matrix $F:X\times Y\to\{0,1\}$ let $D(F)$ be its deterministic communication complexity and $R_0^{\mathrm{pub}}(F)$ its public-coin zero-error randomized communication complexity (worst-case cost; the protocol never errs and outputs $\perp$ with probability at most $1/2$ on every input). Is there a constant $c$ such that $D(F)\le c\,R_0^{\mathrm{pub}}(F)^2$ for every finite Boolean matrix $F$?

## Known

Hatami and Hatami ('Structure in Communication Complexity and Constant-Cost Complexity Classes', arXiv:2401.14623v2, updated July 2026, Section 5), after Theorem 5.1 ([DHP+22, Theorem 2.1]: $R_0^{\mathrm{pub}}(F)\ge\Omega(D(F)^{1/4})$ for every Boolean matrix, so in particular $\mathsf{ZPP}_0=\mathsf{P}_0$): "It is an open problem whether this bound can be improved to $\Omega(\sqrt{D(F)})$, which, if true, would be sharp." The point is a bound independent of the matrix size: by Newman's lemma public and private coins differ by $O(\log n)$ only for $n$-bit inputs. Other questions from the same survey: CS-F-CPLX-0242 ($\mathsf{BPP}_0\subseteq\mathsf{UPP}_0$) and CS-F-CPLX-0316 (monochromatic rectangles); the query-complexity analogue is different (CS-F-CPLX-0196). arXiv and web searches in December 2026 found no resolution.

## Sources

- [Structure in Communication Complexity and Constant-Cost Complexity Classes](https://arxiv.org/abs/2401.14623)
