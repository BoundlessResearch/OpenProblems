# Necessary and Sufficient Observability-Contract Invariants for Zero-Silent-Error Cross-Source Network Telemetry Linkage

## Question

1. **Minimum Metadata Bit-Overhead**: For a given 5-tuple reuse rate $\lambda_{\mathrm{reuse}}$, clock-skew bound $\Delta_{\mathrm{clk}}$, NAT fan-in $k_{\mathrm{NAT}}$, and export window $W$, determine the exact minimum per-record cross-exporter metadata overhead $b^*$ (in bits, e.g., packet-hash sketches or synchronized epoch tokens) necessary and sufficient to achieve zero-silent-error linkage with recall at least $1 - \varepsilon$.
2. **Characterization of Decidable Compatibility**: Characterize the exact algebraic conditions on $(\pi_F, \pi_A)$ under which a linkage rule can decide in $O(1)$ or $O(\log |F|)$ time whether a surviving singleton match is uniquely consistent with a single-session packet history versus potentially mixed (requiring $\mathrm{abstain}$).
3. **Impossibility Under Truth-Blind 5-Tuple Exports**: Prove tight information-theoretic lower bounds on the unavoidable abstention rate (or silent mixed-record error rate) when exporters are restricted to standard IPFIX/Suricata 5-tuple and timestamp schemas without shared packet-level digest fields.

## Known

Network security operations routinely join flow-export records (NetFlow/IPFIX) with intrusion-detection alerts (e.g., Suricata) using 5-tuple and timestamp matching, treating any unique surviving match as a ground-truth same-session label. Because export interfaces omit cross-source session identifiers, ephemeral port reuse, clock skew, Network Address Translation (NAT), export windowing, and differing sessionization rules can render a single exported record compatible with multiple distinct packet histories.

Using a pre-export packet-owner ground-truth ledger across $12$ mechanism arms, $12$ pseudorandom seeds, two Suricata versions, and two independent exporter stages ($3{,}456$ generator-side pairs in $576$ toolchain invocations), Canay, Ozkurt, and Garri (2026) demonstrated that truth-blind linkage rules suffer silent mixed-record corruption: multiplicity abstention never triggered, and in five unsafe arms every surviving singleton join was a mixed-record linkage. Moreover, no downstream ML classifier can repair this corruption once records are joined. Determining the minimal observability-contract invariants and exporter metadata required to guarantee abstention-sound telemetry linkage (zero silent mixed-record joins) remains open.

Primary source open-problem statement: "Improving a downstream classifier cannot restore the missing relationship because the classifier receives the already joined unit."

## Sources

- [Silent Mixed-Record Linkage in Network Security Telemetry: Packet-Truth Evaluation of Flow and Alert Correlation Under Observability Contracts (arXiv:2612.48033)](https://arxiv.org/abs/2612.48033)
