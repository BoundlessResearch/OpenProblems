# Is first-order definability of regular word functions decidable?

## Question

A regular word function is a partial function $f:\Sigma^*\to\Gamma^*$, for finite alphabets $\Sigma,\Gamma$, computed by a deterministic two-way finite transducer (2DFT) with endmarkers (Engelfriet–Hoogeboom). It is first-order definable if it is an FO word transduction over the linear-order ($<$) signature under classical origin-less semantics (contrasting Bojańczyk, ICALP 2014), equivalently (Carton–Dartois, CSL 2015, `arXiv:2103.15651`) if it is computed by some aperiodic 2DFT, that is, one whose transition monoid of crossing behaviours satisfies $B(u^{m+1})=B(u^m)$ for some $m\ge1$ and all words $u$. Is there an algorithm that, given a 2DFT, decides whether the function it computes is first-order definable?

## Known

Nathan Lhote ("Towards an algebraic characterization of rational word functions", `arXiv:1506.06497`, 2015, sole author) writes: *"However it is not known if one can decide if a given regular function is FO definable."* FO transductions coincide with aperiodic 1-bounded streaming string transducers (Filiot–Krishna–Trivedi, FSTTCS 2014; extended to copyless / $k$-bounded SSTs by Dartois–Jecker–Reynier, DLT 2016 / *IJFCS* 2018, `arXiv:1506.04059`) and with aperiodic two-way transducers (Carton–Dartois, CSL 2015).

For rational (one-way) functions, Filiot, Gauwin, and Lhote (`arXiv:1705.03726`, *LMCS* 15(4:16), 2019) prove that FO-definability is **PSPACE-complete when the input is given as a bimachine** (Corollary 5.6, Proposition 5.7) and decidable for one-way transducers (1NFT); for 1NFT inputs, the complexity is only known to lie between **PSPACE and 2-EXPTIME** (Muscholl and Puppis, STACS 2019, Theorem 10), and whether it is in PSPACE is the separate site entry `CS-D-LANG-0127`. Bose, Krishna, Muscholl, and Puppis ("One-way resynchronizability of word transducers", `arXiv:2101.08011`, FoSSaCS 2021) likewise note that FO-definability of regular functions remains open in general. arXiv and web searches in December 2026 found no resolution. Related site entry: `CS-F-LOG-0037` (FO-definability of regular tree languages).

## Sources

- [Towards an algebraic characterization of rational word functions (arXiv:1506.06497)](https://arxiv.org/abs/1506.06497)
- [One-way resynchronizability of word transducers (FoSSaCS 2021, arXiv:2101.08011)](https://arxiv.org/abs/2101.08011)
