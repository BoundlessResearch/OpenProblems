# CS-H-CI-0099 · Separating causal performance contributions

Bin Huang (@benny108). OpenAI Codex assisted with design, writing and Lean code.

[Catalog question](https://boundlessresearch.github.io/OpenProblems/brief/CS-H-CI-0099.txt) · [Kıcıman et al.](https://arxiv.org/abs/2305.00050)

Hold causal questions, grading and random seeds fixed. Consider correctness under all eight combinations of enabling domain knowledge K, reasoning chain R and training-corpus priors P. Each disabled mechanism uses a fixed reference behavior. These interventions are hypothetical. Prompt changes alone cannot certify them. The response table allows arbitrary interactions and harmful effects.

We propose the Shapley allocation, averaging each mechanism's marginal gain over the six orders of enabling the mechanisms. The source leaves the attribution rule open. Divide the coordinates by six for counts or by 6n for accuracy on a nonempty panel.

The first claim describes every jointly possible allocation given both endpoint responses item by item. For one item changing from wrong to right, all credit can go to any one channel. Congruences retain finite-panel constraints. The second asks when exact weighted score measurements admit a decoder valid on every panel. The difference test includes individual conditions and calibrated mixtures after clearing rational denominators. Include endpoints in the design when available.

Applying this proposed formalization to a real model requires evidence linking measurements to the stipulated interventions.
