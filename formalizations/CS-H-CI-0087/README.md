# Adaptive lower bounds for robust discounted policy values

[CS-H-CI-0087, B9](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0087.json) asks for finite-sample or anytime-valid inference. This statement covers finite state and action spaces, known rewards, stationary deterministic target policies and multiplicative transition sensitivity. See [Bennett et al.](https://arxiv.org/abs/2404.00099) for related robust policy evaluation.

For a positive sample cap N, take B = sqrt(N/α). At each draw the collector chooses a row using observed history. The conditional next-state distribution must equal the fixed observational law of that row. For any candidate vector, subtract the maximum empirical Bellman excess divided by one minus the discount. The resulting lower vector is simultaneously valid through N for every admissible transition law. A rarely visited row can retain only the floor guarantee.

The return horizon is infinite. The formal monitoring horizon is finite. The accompanying paper separately derives unbounded monitoring by allocating error across increasing caps.

Bin Huang (@benny108), assisted by OpenAI Codex.
