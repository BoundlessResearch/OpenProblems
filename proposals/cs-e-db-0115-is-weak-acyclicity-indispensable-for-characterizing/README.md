# Is weak acyclicity indispensable for characterizing union-closed sets of TGDs as LAV TGDs?

## Question

A tuple-generating dependency (TGD) over a relational schema has the form $\forall\bar x(\varphi(\bar x)\to\exists\bar y\,\psi(\bar x,\bar y))$; it is local-as-view (LAV) if its body is a single atom. A set $\Sigma$ of TGDs is closed under union if whenever finite instances $I_1,I_2$ both satisfy $\Sigma$ then so does $I_1\cup I_2$. Theorem 4.1 of ten Cate, Fontaine and Kolaitis shows every weakly acyclic union-closed set of TGDs is logically equivalent to a set of LAV TGDs. Does this hold without the weak-acyclicity hypothesis — i.e. is every union-closed finite set of TGDs finitely equivalent to a set of LAV TGDs?

## Known

ten Cate, Fontaine and Kolaitis (On the Data Complexity of Consistent Query Answering, ICDT 2012, pp. 22–33) prove Theorem 4.1: every set of LAV TGDs is closed under union, and every weakly acyclic set of TGDs closed under union is logically equivalent to a set of LAV TGDs (the proof builds finite chases, whose termination relies on weak acyclicity). They state: “We leave it as open problem whether or not the weak acyclicity hypothesis is indispensable in establishing Theorem 4.1.” No resolution dropping weak acyclicity on finite instances was found (web/arXiv, December 2026). Other site database entries CS-E-DB-0004/0018/0025/0033/0035/0090 concern chase termination, CQA rewritability and quasi-inverses, which differ. The Lean statement reads “logically equivalent” as finite-instance equivalence (matching the paper's finite database setting) and formalises the dispensable direction, whose negation is indispensability.

## Sources

- [On the Data Complexity of Consistent Query Answering (ICDT 2012)](https://openproceedings.org/2012/conf/icdt/CateFK12.pdf)
