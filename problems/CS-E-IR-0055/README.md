# Separating Retrieval Loss from Cross-Lingual Evidence Integration Error in Multilingual Deep Research Agents

## Question

Consider a multi-step deep research agent interacting with a multilingual corpus $\mathcal{D} = \bigcup_{\ell \in \mathcal{L}} \mathcal{D}_\ell$ across $|\mathcal{L}| = 12$ languages to answer a complex query $q$ in language $\ell_q$ whose supporting evidence spans documents in target languages $\mathcal{L}_e \neq \{\ell_q\}$. On Cross-Lingual BrowseComp-Plus (XBCP), Lu et al. (arXiv:2606.15345v2) observe sharp drops in evidence recall, calibration, and citation fidelity under translated evidence, and crucially show that agent accuracy still degrades significantly even under oracle retrieval, exposing an independent agent-side bottleneck in integrating language-mismatched evidence. Develop a formal error-decomposition framework that separates cross-lingual retrieval recall loss, translation/alignment distortion, and multi-hop cross-lingual synthesis error under oracle vs. learned retrievers, and prove sample-complexity or calibration bounds characterizing when an agent can achieve language-invariant citation faithfulness across low- and high-resource evidence languages.

## Known

Deep research agents increasingly synthesize scientific, legal, and web evidence across languages, yet monolingual evaluation masks severe cross-lingual calibration and citation failures. Grounded in XBCP (arXiv:2606.15345v2), this problem targets principled error decomposition and calibration guarantees for multilingual agentic retrieval.

## Sources

- [Beyond Monolingual Deep Research: Evaluating Agents and Retrievers with Cross-Lingual BrowseComp-Plus (arXiv:2606.15345)](https://arxiv.org/abs/2606.15345)
