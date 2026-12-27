# CS-H-CI-0107 · Computational and sample complexity of LLM causal ability

Bin Huang (@benny108). OpenAI Codex assisted with the design, text and Lean code.

[Catalog question](https://boundlessresearch.github.io/OpenProblems/brief/CS-H-CI-0107.txt) · [Repository brief](https://github.com/BoundlessResearch/OpenProblems/blob/main/site/brief/CS-H-CI-0107.txt)

This is a candidate formal statement. No solution or empirical performance claim is made.

The catalog asks how prompt choice, question count and causal hypotheses affect graph discovery. The proposed model treats the language model as a history-dependent experiment. Even a deterministic model, a completely uninformative model and repeated correlated errors fit the protocol. The likelihood table is available to the planner. A query has no direct access to the hidden graph.

The three claims describe the same fixed-budget task. First, a recursion on unnormalized posterior weights gives an exact feasibility test for every rational success threshold. Second, it tracks terminal hypothesis evaluations in the full computation tree. Third, the transcript capacity gives a necessary condition independent of planner speed. The least feasible budget is the sample complexity. If none exists, it is infinite.

For H equiprobable graphs and A possible replies per call, success at least α requires A^t ≥ αH. For the 2^m orientations of m disjoint edges, binary answers and perfect recovery require at least m calls on 2m vertices. The catalog mentions log n / log log n without specifying its observation model. That rate cannot be universal for binary replies on this family. One intervention can reveal several edges, so its cost requires explicit conversion before comparison.

The decision model draws on [controlled sensing](https://arxiv.org/abs/1205.0858). For a different cost unit see [Learning Causal Graphs with Small Interventions](https://arxiv.org/abs/1511.00041). The quantization, prior and exact recovery criterion are modeling choices. The result would not estimate the price of calibrating an unknown language model.

For a fixed horizon, finitely many histories are reachable. Rational reply laws on these histories admit a common denominator by taking their least common multiple. Unreachable histories can use a constant reply. With P prompts, Q questions and H hypotheses, each live policy makes t calls. The exhaustive planner branches over PQH actions and A replies per step, giving H(PQHA)^t terminal graph evaluations. This operation count is specific to the planner and does not assert computational optimality.
