# Is weak regularity (weak bisimilarity to some finite-state process) decidable for Basic Parallel Processes?

## Question

A BPP system is a finite set of rules $X\xrightarrow{a}\alpha$ where $X$ is a process constant, $a$ is a visible action or the silent action $\tau$, and $\alpha$ is a finite multiset of constants; a process is a finite multiset of constants running in parallel, and a step rewrites one occurrence of a constant by a rule. A process is weakly regular if it is weakly bisimilar to some finite-state labelled transition system. Is there an algorithm that, given a BPP system and a process, decides whether the process is weakly regular?

## Known

Srba ('Complexity of Weak Bisimilarity and Regularity for BPA and BPP', BRICS Report RS-00-16, 2000; MSCS 2003) writes in the abstract: "Weak regularity (finiteness) of BPA and BPP is not known to be decidable either", and in Section 1 calls decidability of weak bisimilarity and weak regularity for BPA and BPP "well known open problems"; he improves Mayr's $\Pi_2^P$-hardness of weak regularity for BPP to PSPACE-hardness. Srba's 'Roadmap of Infinite Results' (version of October 2013, Section 4.2) still lists weak regularity of BPP as "?" with a PSPACE-hard lower bound, for both unnormed and normed BPP; strong regularity of BPP is PSPACE-complete (Kot; Srba). Weak bisimilarity of a BPP process with a given finite-state process is decidable (in PSPACE, by the Roadmap table), but weak regularity asks for the existence of some finite-state process. Related entries: weak bisimilarity on BPP (CS-D-VER-0018), strong regularity of PA (CS-D-VER-0065) and weak regularity of pushdown processes (CS-D-VER-0077, which covers BPA but not BPP). arXiv and web searches in December 2026 found no resolution.

## Sources

- [Complexity of Weak Bisimilarity and Regularity for BPA and BPP (BRICS RS-00-16)](https://www.brics.dk/RS/00/16/BRICS-RS-00-16.pdf)
- [Roadmap of Infinite Results](https://people.cs.aau.dk/~srba/roadmap/roadmap.pdf)
