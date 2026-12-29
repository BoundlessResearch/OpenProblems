# Can a single edit increase the number of BWT runs by a factor $\Omega(\log n)$ on a family of words with $r=\omega(1)$?

## Question

For a word $w$ over a finite ordered alphabet let $r(w)$ be the number of maximal equal-letter runs of $\mathrm{BWT}(w)$, the word of last letters of the lexicographically sorted cyclic rotations of $w$. Is there an infinite family of words $w$ with $r(w)\to\infty$ (i.e. $r=\omega(1)$) such that for each $w$ some single edit $w'$ (insertion, deletion or substitution of one character) satisfies $r(w')\ge c\,r(w)\log|w|$ for a constant $c>0$?

## Known

Akagi, Funakoshi and Inenaga show that one edit changes $r$ by a multiplicative factor at most $O(\log n\log r)$. Giuliani, Inenaga, Lipták, Romana, Sciortino and Urbina (Bit catastrophes for the Burrows-Wheeler Transform, arXiv:2404.10426, Theory Comput. Syst. 2025) construct, for each edit operation, infinite families of binary words with $r=2$ on which one edit multiplies $r$ by $\Theta(\log n)$, matching the upper bound when $r=O(1)$. In Section 6 they ask: "First, we ask whether there exist families of words with $r=\omega(1)$ for which edit operations can cause a multiplicative increase of $\Omega(\log n)$. In other words, is the bit catastrophe effect restricted to words on which the compression power of $r$ is maximal?" They use the variant of $r$ without an end-of-string symbol (cyclic rotations), as in combinatorics on words; so does the Lean statement, which lets any of the three edit operations provide the increase. arXiv searches (December 2026) found no answer. Other BWT-run problems on the site: CS-E-IR-0009 (reversal), CS-E-IR-0026.

## Sources

- [Bit catastrophes for the Burrows-Wheeler Transform](https://arxiv.org/abs/2404.10426)
