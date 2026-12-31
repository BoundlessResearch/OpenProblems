# Equality of Linear-Time Turing Machines and Linear-Time Random-Access Machines

## Question

Does $\mathrm{DTIMER}(n) = \mathrm{DTIME}(n)$ hold for binary languages? Here $\mathrm{DTIME}(n)$ is the class of languages decided in $O(n)$ time by a deterministic **multitape** Turing machine, and $\mathrm{DTIMER}(n)$ is the class of languages decided in $O(n)$ time by a deterministic **random-access** Turing machine (a multitape Turing machine equipped with an additional non-erasing binary address query tape and query state giving $O(1)$-time access to any addressed bit of the read-only input).

## Known

From the source abstract (arXiv:2509.09657):

> "We study uniformity conditions for parameterized Boolean circuit families."


- **Machine models:** Following Vollmer (*Introduction to Circuit Complexity*, Appendix A4) and Hegeman, Martens, and Laarman (IPEC 2025, Section 2.4), a random-access Turing machine is a deterministic multitape Turing machine augmented with a read-only input tape and a special query tape / query state: entering the query state returns the $a$-th input bit (or out-of-bounds) in one step for the binary address $a$ written on the query tape, **without** erasing the query tape. In contrast, $\mathrm{DTIME}(n)$ denotes linear time on standard sequential multitape deterministic Turing machines (Definition 7).
- **Motivation in circuit uniformity:** Ruzzo (1981) defined linear-time uniformity (`linear-BD-uniformity`) via $\mathrm{DTIME}(n)$ on binary-encoded direct connection languages, whereas Barrington, Immerman, and Straubing (1990) defined `logtime-D-uniformity` via $\mathrm{DTIMER}(\log n)$. Hegeman, Martens, and Laarman (IPEC 2025, Theorem 12) showed that linear-BD-uniform $\mathsf{AC}^0$ equals logtime-D-uniform $\mathsf{AC}^0$ at the complexity-class level, while noting that Regan and Vollmer's (1997, Section 4) stronger claim that the uniformity conditions coincide per circuit family appears to silently assume $\mathrm{DTIMER}(n) = \mathrm{DTIME}(n)$, which remains open.
- **Related bounds:** Clearly $\mathrm{DTIMER}(\log n) \subseteq \mathrm{DTIME}(n \log n)$ (Regan and Vollmer 1997), and random-access queries allow non-sequential jumping across the $n$-bit input with $O(1)$ amortized address modifications, whereas sequential multitape TMs must move tape heads linearly across work tapes and input; whether linear-time random input access adds power over linear-time multitape TMs (and likewise whether random-access TMs can multiply $m$-bit integers in $O(m)$ time) remains open. (Note: single-tape $\mathrm{DTIME}(n)$ is strictly weaker by Hennie's $\Omega(n^2)$ palindrome bound, and Word-RAM with indirect read/write memory differs from random-access input-only TMs.)

## Sources

- Steef Hegeman, Jan Martens, and Alfons Laarman, *"Uniformity Within Parameterized Circuit Classes"*, 20th International Symposium on Parameterized and Exact Computation (IPEC 2025), LIPIcs Vol. 358, pp. 27:1–27:16 (`10.4230/LIPIcs.IPEC.2025.27`), Sections 2.2, 2.4, and 2.5 (p. 27:6); preprint `arXiv:2509.09657v1`.
- Kenneth W. Regan and Heribert Vollmer, *"Gap-languages and log-time complexity classes"*, *Theoretical Computer Science* 188(1):101–116 (1997).
