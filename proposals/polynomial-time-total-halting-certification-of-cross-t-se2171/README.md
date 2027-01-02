# Polynomial-Time Total Halting Certification of Cross-Tool Coding-Agent Instruction File Conflicts Over Overlapping Operational Scopes

## Question

Resolve the open problem **Polynomial-Time Total Halting Certification of Cross-Tool Coding-Agent Instruction File Conflicts Over Overlapping Operational Scopes** in Software Maintenance and Configuration Consistency for Coding Agents. Specifically, prove or disprove the formal proposition `CuratedFormal10Batch746D4D6.Domain4.SE2171_CrossToolInstructionConflictCertifier` specified in the accompanying standalone Lean 4 file `formal.lean` (which defines all underlying discrete models, complexity or correctness predicates, and verified sanity check `sanity_SE2171` in Core Lean 4 with zero third-party dependencies).

## Known

This frontier open problem arises from Aditi Patodiya (2026-11-30, accepted at ACM/SIGAPP SAC 2027), arXiv:2612.00485v1 [cs.SE], Context Clash: Prevalence and Limits of Lightweight Detectors for Cross-Tool Coding-Agent Instruction Conflicts (https://arxiv.org/abs/2612.00485) in Software Maintenance and Configuration Consistency for Coding Agents.

Background from the primary source abstract: Repository-level instructions act as persistent configuration for coding agents, yet projects increasingly maintain parallel files for different tools. These files can appear reasonable in isolation while prescribing incompatible actions. We estimate how often such cross-tool conflicts occur and test whether lightweight screeners can distinguish them from legitimate tool-specific guidance. Two annotators independently reviewed every eligible file pair in a probability sample of 128 repositories, followed by evidence-based adjudication. Conflicts affect roughly one in five eligible repositories and most often concern commands or toolchains. Under either annotator's independent labels, the lower confidence bound stays above one in ten. We evaluate lexical similarity, natural language inference (NLI), and a structured-atom model on a repository-disjoint held-out benchmark. At thresholds chosen to target high precision, each recovers at most one held-out conflict. In an exploratory post hoc analysis, the 37 pairs that NLI ranks highest contain 13 of the 23 held-out conflicts, which suggests NLI could help prioritize human review. These results establish cross-tool inconsistency as a measurable maintenance problem and provide a benchmark that separates conflicts from legitimate tool-specific differences.

Verbatim excerpt from the primary source abstract: "These results establish cross-tool inconsistency as a measurable maintenance problem and provide a benchmark that separates conflicts from legitimate tool-specific differences."

## Sources

- [Context Clash: Prevalence and Limits of Lightweight Detectors for Cross-Tool Coding-Agent Instruction Conflicts (arXiv:2612.00485)](https://arxiv.org/abs/2612.00485)
