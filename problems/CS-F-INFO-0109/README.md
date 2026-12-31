# Tight Outer Bounds and Efficient Optimal Constructions for Correlated ON-OFF Information-Theoretic Privacy With $N > 2$ Sources

## Question

Consider a single-server causal ON-OFF privacy system with $N > 2$ information sources $\{W_i : i \in \mathcal{N}\}$, $\mathcal{N} := \{1,\dots,N\}$, where at each discrete time $t \in \mathbb{N}$ source $W_i$ generates an independent uniform message $W_{i,t} \in \{0,1\}^L$ of length $L$. A user's source requests $\{X_t : t \in \mathbb{N}\}$ over $\mathcal{N}$ evolve according to a time-invariant Markov chain with transition matrix $P$ and initial distribution $\pi_0$, while an independent privacy-status sequence $\{F_t : t \in \mathbb{N}\}$ over $\{\mathrm{ON}, \mathrm{OFF}\}$ (with $F_0 = \mathrm{ON}$ and causal history $F_{[t]}$ public to both user and server) specifies the set $\mathcal{B}_t := \{i \le t : F_i = \mathrm{ON}\}$ of requests that must remain protected up to time $t$, with $\tau := \tau(t) = \max \mathcal{B}_t$.

At each time $t$, using causal queries/requests and local randomness $S_{[t]}$, the user sends a query $Q_t = \rho_t(X_{[t]}, F_{[t]}, S_{[t]})$, the server responds with an answer $A_t = \phi_t(Q_t, W_{1,t}, \dots, W_{N,t})$ of deterministic length $\ell(Q_t) \in \{0, \dots, NL\}$, and the user decodes $\hat{W}_{X_t} = \psi_t(A_t, X_t, S_t)$. A scheme must satisfy:
1. **Zero-error decodability:** $\Pr(\hat{W}_{X_t} \neq W_{X_t}) = 0$ for all $t \in \mathbb{N}$.
2. **Causal perfect privacy:** $I(X_{\mathcal{B}_t}; Q_t \mid Q_{[t-1]}) = 0$ for all $t \in \mathbb{N}$ (equivalently $X_\tau \perp Q_t \mid Q_{[t-1]}$ by Markovity).

A download-rate tuple $(R_t : t \in \mathbb{N})$ is achievable if there exists a valid scheme with $\mathbb{E}[\ell(Q_t)] / L \le 1 / R_t$ for all $t \in \mathbb{N}$. For general $N > 2$ sources, arbitrary Markov transition matrices $P$, and arbitrary ON-OFF privacy patterns $\{F_t\}$, find tight converse outer bounds characterizing the achievable download-rate region $(R_t : t \in \mathbb{N})$ together with computationally efficient ($\mathrm{poly}(N)$-time) constructions of ON-OFF privacy schemes achieving them.

> "For N > 2, finding tighter outer bounds and efficient constructions of ON-OFF privacy schemes that would achieve them remains an open question."
> — Fangwei Ye, Carolina Naim, and Salim El Rouayheb, *ON-OFF Privacy in the Presence of Correlation* (`arXiv:2004.04186v2`, Abstract and Section I-C).

*Formalization note (`prose_only`):* Capturing the open question requires both information-theoretic converse quantification over arbitrary coded schemes $(\rho_t, \phi_t, \psi_t)$ of arbitrary blocklength $L$ with conditional Shannon mutual-information constraints $I(X_{\mathcal{B}_t}; Q_t \mid Q_{[t-1]}) = 0$ and polynomial-time in-$N$ algorithmic constructibility of optimal ON-OFF privacy schemes. The submitted batch Lean declaration (the mathematical statement, `SC1619_OpenProblem` / `sc1619_tight_unit_gap`) reduces the problem to an algebraic identity over unconstrained fields, so this problem is staged as prose-only.

## Known

From the source abstract (arXiv:2004.04186):

> "We formulate and study the problem of ON-OFF privacy."


- **Single-switch $N = 2$ baseline and full $N = 2$ tightness:** Naim, Ye, and El Rouayheb (ISIT 2019) introduced ON-OFF privacy for $N = 2$ sources with a single ON-to-OFF transition. Ye, Naim, and El Rouayheb (`arXiv:2004.04186v2`, *IEEE Trans. Inf. Theory* 2021, Theorem 3) prove that for $N = 2$ with arbitrary transition matrix $P = \begin{pmatrix} 1-\alpha & \alpha \\ \beta & 1-\beta \end{pmatrix}$ and arbitrary causal privacy pattern, a rate tuple $(R_t : t \in \mathbb{N})$ is achievable if and only if
  $$
  \frac{1}{R_t} \ge 1 + |1 - \alpha - \beta|^{t - \tau}.
  $$
- **General outer bounds for arbitrary $N$:** By partitioning queries $Q_t$ according to the decodable message subset $Y_t \in \mathcal{P}(\mathcal{N})$ and proving $\mathbb{E}[|Y|] \ge \sum_{x \in \mathcal{N}} \max_{u \in \mathcal{N}} p(x \mid u)$ whenever $Y \perp U$ and $p(x, y) = 0$ for $x \notin y$ (Lemma 2), Theorem 1 establishes
  $$
  \frac{1}{R_t} \ge \sum_{q_{[t-1]}} p(q_{[t-1]}) \sum_{x_t \in \mathcal{N}} \max_{x_\tau \in \mathcal{N}} p(x_t \mid x_\tau, q_{[t-1]}),
  $$
  and Corollary 1 yields the history-independent bound $\frac{1}{R_t} \ge \sum_{x_t \in \mathcal{N}} \max_{x_\tau \in \mathcal{N}} p(x_t \mid x_\tau)$.
- **Polynomial-time inner bound via uncoded subset queries:** Defining the ordered conditional likelihood sums $\lambda_i(t, q_{[t-1]}) = \sum_{x \in \mathcal{N}} p(X_t = x \mid X_\tau = x_\tau^{(x,i)}, q_{[t-1]})$ and $\theta_i(q_{[t-1]}) = \min(1, \lambda_i) - \min(1, \lambda_{i-1})$, Theorem 2 establishes achievability whenever
  $$
  \frac{1}{R_t} \ge \sum_{q_{[t-1]}} p(q_{[t-1]}) \sum_{i=1}^N i\,\theta_i(q_{[t-1]}),
  $$
  constructed by Algorithm 1 in worst-case $O(N^6)$ time (sparse representation over $\mathcal{P}(\mathcal{N})$, avoiding direct solution of the one-step conditional linear program of $N^2 2^N$ variables and $(N+2)N 2^{N-1}$ constraints).
- **Strict gap for $N > 2$:** For an $N$-state symmetric Markov chain ($P_{i,i} = \alpha$, $P_{i,j} = \frac{1-\alpha}{N-1}$ for $i \neq j$) with $\tau = 0$ and $t = 1$ (Example 1), the inner and outer bounds match when $\alpha \ge 1/N$ ($1/R_1 = N\alpha$), whereas for $\alpha < 1/N$ they leave a strict gap:
  $$
  \frac{N(1 - \alpha)}{N - 1} = \frac{1}{R_1^O} \le \frac{1}{R_1} \le \frac{1}{R_1^I} = 2 - N\alpha.
  $$
- **Follow-up variants and 2021--2026 status:** Subsequent lines of work address non-causal past-and-future lookahead windows (`arXiv:2104.05135`, *IEEE Trans. Inf. Forensics Secur.*, vol. 16, pp. 2104--2117, Jan. 2021, solving only special Markov families via LP), multi-server intermittent PIR (`arXiv:2106.00740`, *IEEE J. Sel. Areas Commun.*, vol. 40, no. 3, pp. 927--939, Mar. 2022), genomic genotype redaction (`arXiv:2007.05139`, *IEEE Trans. Inf. Theory*, vol. 68, no. 6, pp. 4090--4105, Jun. 2022), and strong stationary times for prefix erasure mechanisms (`arXiv:2601.16857v2`, Apr. 2026). None closes the general single-server $N > 2$ converse-vs-achievability gap or gives an optimal $\mathrm{poly}(N)$ scheme for arbitrary Markov chains.

## Sources

- Fangwei Ye, Carolina Naim, and Salim El Rouayheb, "ON-OFF Privacy in the Presence of Correlation", *IEEE Transactions on Information Theory*, vol. 67, no. 11, pp. 7438--7457, Nov. 2021, [arXiv:2004.04186v2](https://arxiv.org/abs/2004.04186), Sep 13, 2021.
- Carolina Naim, Fangwei Ye, and Salim El Rouayheb, "ON-OFF Privacy with Correlated Requests", *Proc. IEEE ISIT 2019*.
- Fangwei Ye, Carolina Naim, and Salim El Rouayheb, "ON-OFF Privacy Against Correlation Over Time", *IEEE Transactions on Information Forensics and Security*, vol. 16, pp. 2104--2117, Jan. 2021, [arXiv:2104.05135](https://arxiv.org/abs/2104.05135).
- Fangwei Ye and Salim El Rouayheb, "Intermittent Private Information Retrieval with Application to Location Privacy", *IEEE Journal on Selected Areas in Communications*, vol. 40, no. 3, pp. 927--939, Mar. 2022, [arXiv:2106.00740](https://arxiv.org/abs/2106.00740).
- Fangwei Ye, Zonghong Liu, Parimal Parag, and Salim El Rouayheb, "Perfect Privacy and Strong Stationary Times for Markovian Sources", [arXiv:2601.16857v2](https://arxiv.org/abs/2601.16857), Apr 21, 2026.
