# Polynomial-Time Sound Verification of Polylogarithmic-Time Stateful 2D Range-Aggregation Accelerators Under Signed Bag-Semantics Row Deltas

## Question

Resolve the open problem **Polynomial-Time Sound Verification of Polylogarithmic-Time Stateful 2D Range-Aggregation Accelerators Under Signed Bag-Semantics Row Deltas** in Database Query Acceleration and Verified Incremental Maintenance. Specifically, prove or disprove the formal proposition `CuratedFormal10Batch746D4D6.Domain5.DB2170_VerifiedSublinearQueryAcceleratorMaintenance` specified in the accompanying standalone Lean 4 file `formal.lean` (which defines all underlying discrete models, complexity or correctness predicates, and verified sanity check `sanity_DB2170` in Core Lean 4 with zero third-party dependencies).

## Known

This frontier open problem arises from Akhilesh Balasingam, Amadou Ngom, Geoffrey X. Yu, Tim Kraska (MIT CSAIL, 2026-11-04, PVLDB 20(1) 2027), arXiv:2610.20527v3 [cs.DB], JetStream: Generating Verified Query Accelerators for Existing Database Systems (https://arxiv.org/abs/2610.20527) in Database Query Acceleration and Verified Incremental Maintenance.

Background from the primary source abstract: Recent work has shown that LLMs can synthesize highly instance-optimized database systems for fixed workloads, but to date these systems only replace the DBMS's native storage and assume static data: users must migrate their data, often give up ad-hoc queries, lose acceleration once the data changes, and lack formal correctness guarantees. We present JetStream, which instead generates query-specific accelerators that extend an existing DBMS. Given a set of parameterized query templates, a staged agentic workflow synthesizes accelerators that run directly over the DBMS's native tables and may maintain custom auxiliary state, while the host DBMS remains responsible for storage, transactions, recovery, and all the other queries. A fixed, engine-neutral substrate keeps auxiliary state transactionally consistent under writes, while generated backend adapters handle engine-specific hooks. JetStream generates two kinds of accelerators: tested accelerators, which may use any optimization and are validated by differential testing, and verified accelerators, which trade some performance for a machine-checked proof that every answer satisfies a trusted specification derived from the SQL. On TPC-H at SF=20, JetStream achieves a $584\times$ geomean read speedup over DuckDB ($89\times$ verified) and retains $139\times$ ($46\times$ verified) under a continuous update stream of 10,000 modified rows per second.

Verbatim excerpt from the primary source abstract: "On TPC-H at SF=20, JetStream achieves a $584\times$ geomean read speedup over DuckDB ($89\times$ verified) and retains $139\times$ ($46\times$ verified) under a continuous update stream of 10,000 modified rows per second."

## Sources

- [JetStream: Generating Verified Query Accelerators for Existing Database Systems (arXiv:2610.20527)](https://arxiv.org/abs/2610.20527)
