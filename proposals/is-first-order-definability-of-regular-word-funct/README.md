# Is first-order definability of regular word functions decidable?

## Question

A regular word function is a partial function $f:\Sigma^*\to\Gamma^*$, for finite alphabets $\Sigma,\Gamma$, computed by a deterministic two-way finite transducer (2DFT) with endmarkers (Engelfriet–Hoogeboom). It is first-order definable if it is an FO word transduction, equivalently (Carton–Dartois, CSL 2015) if it is computed by some aperiodic 2DFT, that is, one whose transition monoid of crossing behaviours satisfies $B(u^{m+1})=B(u^m)$ for some $m\ge1$ and all words $u$. Is there an algorithm that, given a 2DFT, decides whether the function it computes is first-order definable?

## Known

Nathan Lhote (Towards an algebraic characterization of rational word functions, arXiv:1506.06497, 2015) writes: "However it is not known if one can decide if a given regular function is FO definable." (The supplied set credited this sentence to Filiot, Gauwin and Lhote under a different title; the preprint has Lhote as sole author.) FO transductions coincide with aperiodic streaming string transducers (Filiot–Krishna–Trivedi, FSTTCS 2014) and with aperiodic two-way transducers (Carton–Dartois, CSL 2015). For rational (one-way) functions, aperiodicity is decidable and PSPACE-complete (Filiot–Gauwin–Lhote); the complexity question there is the separate site entry CS-D-LANG-0127. Bose, Krishna, Muscholl and Puppis (One-way definability of two-way word transducers, FoSSaCS 2021) still describe FO-definability of regular functions as open. Searches of arXiv (aperiodic transducers; FO-definability with transducers; two-way transducers with aperiodic; latest hit 2023) and a web search in December 2026 found no resolution. Related site entry: CS-F-LOG-0037 (FO-definability of regular tree languages).

## Sources

- [Towards an algebraic characterization of rational word functions](https://arxiv.org/abs/1506.06497)
- [One-way definability of two-way word transducers (FoSSaCS 2021)](https://arxiv.org/abs/2101.08011)
