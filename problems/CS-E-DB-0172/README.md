# Constant-Memory Enumeration of Minimal Partial Answers to Ontology-Mediated Queries

## Question

Consider ontology-mediated queries (OMQs) $(\mathbf{S}, \Sigma, q)$ given by a schema $\mathbf{S}$, a finite set $\Sigma$ of guarded tuple-generating dependencies (TGDs), and a conjunctive query (CQ) $q(\bar{x})$. A *partial answer* replaces missing answer positions with a wildcard $\bot$ while preserving consistency with all models of $(D, \Sigma)$ via the universal model (chase); a *minimal partial answer* is one not properly subsumed (by replacing $\bot$ with constants) by another partial answer. Let $\mathsf{CD \circ Lin}$ denote enumeration algorithms with $O(|D|)$ preprocessing time, $O(1)$ delay, and only $O(1)$ *working memory* modified during the enumeration phase (treating preprocessed data structures as read-only), and let $\mathsf{DelayC_{lin}}$ allow polynomial working memory during enumeration.

**Open Problem (`arXiv:2203.09288v1`, Section 5 & Section 7):** For OMQs defined by guarded TGDs and CQs whose self-join-free / canonical treeified forms are free-connex acyclic — and more broadly for all problems placed in $\mathsf{DelayC_{lin}}$ by Lutz and Przybyłko — is enumeration of minimal partial answers possible in $\mathsf{CD \circ Lin}$, avoiding polynomial working memory during the enumeration phase?

## Known

From the source abstract (arXiv:2203.09288):

> "We study the enumeration of answers to ontology-mediated queries (OMQs) where the ontology is a set of guarded TGDs or formulated in the description logic ELI and the query is a conjunctive query (CQ)."


- Lutz and Przybyłko (`arXiv:2203.09288v1`, PODS 2022) proved that enumerating *complete* answers for acyclic free-connex OMQs under guarded TGDs is in $\mathsf{CD \circ Lin}$, whereas enumerating *minimal partial* answers lies in $\mathsf{DelayC_{lin}}$ (using $O(|D|)$-size auxiliary data structures modified during enumeration to filter non-minimal answers) and suffers a negative dichotomy for all-testing compared with complete answers.
- Subsequent work in database enumeration complexity (including follow-up results by Lutz, Przybyłko, and collaborators on OMQs under TGDs up through `arXiv:2603.18709v1`) has studied related query classes under TGDs, while whether minimal partial answers to guarded OMQs collapse from $\mathsf{DelayC_{lin}}$ to $\mathsf{CD \circ Lin}$ remains open.

## Sources

- Carsten Lutz and Marcin Przybyłko, "Efficiently Enumerating Answers to Ontology-Mediated Queries", [arXiv:2203.09288v1](https://arxiv.org/abs/2203.09288), Mar 2022 (PODS 2022), Section 2, Section 5, and Section 7.
