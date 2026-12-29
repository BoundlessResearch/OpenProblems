# Calibrating a treatment odds multiplier

[CS-H-CI-0051, Causal F6](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0051.json) asks how to choose Gamma and determine sample requirements. This partial result uses a binary hidden factor and a binary measurement with known reliability in one stratum. See [Kallus and Zhou](https://arxiv.org/abs/1805.08593) for background on sensitivity to hidden confounding.

The selector uses the empirical mean of the sign of treatment–proxy agreement, divided by the reliability, plus a safety margin. It clips to the parameter range and maps to odds. A second-moment argument bounds failure for every parameter in the interval. A product-overlap argument gives a necessary sample size for all competing selectors and randomized tests.

The last clause bounds the diameter used in the accompanying paper for two proxies. The paper also gives identification and minimax arguments for correlated proxy errors and independent audits. Those further results are outside the formal declaration.

Bin Huang (@benny108), assisted by OpenAI Codex.
