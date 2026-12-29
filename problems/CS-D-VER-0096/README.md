# Is boundedness decidable for VASS of arbitrary dimension with one zero-tested counter and one reset counter (TRVASS)?

## Question

A $d$-dimensional TRVASS ($d\ge 2$) is a vector addition system with states over counters in $\mathbb N^d$ whose transitions are vector additions $\delta\in\mathbb Z^d$ (enabled when the counters stay nonnegative), zero-tests of counter $1$ (enabled iff counter $1$ is $0$) and resets of counter $2$ (counter $2:=0$); all other counters are plain. Given a TRVASS and an initial configuration, is it decidable whether the set of reachable configurations is finite?

## Known

Finkel, Leroux and Sutre (Reachability for Two-Counter Machines with One Test and One Reset, FSTTCS 2018, LIPIcs 122:31) prove that the reachability relation of 2-dimensional VASS with zero-tests on the first counter and resets on the second counter is effectively Presburger-definable; before this even boundedness was open for that class. Their Section 7 recalls that boundedness is undecidable for 3-dimensional VASS with resets on all counters (Dufourd, Finkel and Schnoebelen, ICALP 1998) and decidable for VASS of arbitrary dimension with resets on two counters (Dufourd, Jancar and Schnoebelen, ICALP 1999), and ends with the question "Is boundedness decidable for arbitrary dimension TRVASS?" Reachability and place-boundedness are decidable for VASS with one zero-test (Reinhardt 2008; Bonnet 2011; Finkel and Sangnier 2010; Bonnet, Finkel, Leroux and Zeitoun 2010), so the open case combines one zero-tested and one reset counter beyond dimension 2. A December 2026 arXiv and web search found no resolution. Related but different site entries: CS-D-LANG-0006, CS-D-SWE-0010, CS-D-SWE-0050.

## Sources

- [Reachability for Two-Counter Machines with One Test and One Reset](https://drops.dagstuhl.de/storage/00lipics/lipics-vol122-fsttcs2018/LIPIcs.FSTTCS.2018.31/LIPIcs.FSTTCS.2018.31.pdf)
