# Certified IEEE 1800-2023 Context-Determined Bit-Width, Signedness, and Static Elaboration Soundness Above Typed IR for Synchronous SystemVerilog RTL

## Question

Let $\mathcal{L}_{\mathrm{SV}}$ denote the synchronous two-state synthesizable subset of IEEE 1800-2023 SystemVerilog with parameterized modules, packed vectors, arithmetic/bitwise/shift/concatenation/ternary expressions, procedural blocks (`always_comb`, `always_ff`), and static `generate` constructs. Let $\mathcal{T}_{\mathrm{IR}}$ denote the explicitly typed intermediate representation whose nodes carry explicit bit widths $w \in \mathbb{N}_{\ge 1}$ and signedness tags $s \in \{\mathsf{Signed}, \mathsf{Unsigned}\}$, together with its certified cycle-level transition semantics $\llbracket M \rrbracket_{\mathrm{IR}} : \Sigma_M \times \mathcal{I}_M \to \Sigma_M \times \mathcal{O}_M$.

Let $\llbracket P \rrbracket_{\mathrm{SV}}$ denote the reference IEEE 1800-2023 dynamic operational semantics of a closed parameterized design $P \in \mathcal{L}_{\mathrm{SV}}$ under synchronous clock-cycle abstraction (assuming well-founded combinational scheduling and absence of four-state `X`/`Z` propagation).

**Open Problem.** Construct a total, terminating, kernel-verified static elaboration and typing compiler
$$
\mathcal{E} : \mathcal{L}_{\mathrm{SV}} \to \mathsf{Option}(\mathcal{T}_{\mathrm{IR}})
$$
covering (i) parameter specialization and static `generate` unfolding, (ii) IEEE 1800-2023 context-determined and self-determined bit-width inference, and (iii) signedness propagation and explicit cast insertion, such that:
1. **Bit-Precise Semantic Preservation (Soundness):** For every closed design $P \in \mathcal{L}_{\mathrm{SV}}$ and every $M \in \mathcal{T}_{\mathrm{IR}}$ with $\mathcal{E}(P) = \mathsf{some}(M)$, the elaborated `Typed IR` model is well-typed and cycle-equivalent to the IEEE 1800-2023 semantics:
   $$
   \forall \sigma \in \Sigma_M,\; \forall \iota \in \mathcal{I}_M,\quad \llbracket M \rrbracket_{\mathrm{IR}}(\sigma, \iota) = \llbracket P \rrbracket_{\mathrm{SV}}(\sigma, \iota).
   $$
2. **Completeness on Standard RTL Benchmarks:** $\mathcal{E}$ succeeds on hierarchical two-state synchronous designs (including multi-module RISC-V cores and bus controllers with parameterized widths and mixed signed/unsigned arithmetic) without relying on an unverified external elaborator in the TCB, or equivalently produces a per-module independently kernel-checkable elaboration certificate.

## Known

Foundational hardware verification of off-the-shelf SystemVerilog RTL inside proof assistants such as Rocq or Lean 4 requires a bit-precise semantic bridge from source-level SystemVerilog (IEEE 1800-2023) to a deterministic cycle-level state-transition system. Niu et al. (2026) introduce Cyclith, which decouples static frontend elaboration (delegated to the unverified `slang` compiler) from an in-kernel certified cycle-semantics backend via a typed intermediate representation (`Typed IR`). While Cyclith mechanically certifies equivalence between `Typed IR` and its cycle-level transition system (including mixed blocking/non-blocking assignments and selective submodule flattening), the entire frontend elaboration pipeline above `Typed IR` remains inside the trusted computing base (TCB).

In IEEE 1800-2023, expression evaluation depends subtly on context-determined versus self-determined bit-width propagation, signedness rules (where a single unsigned operand forces unsigned evaluation of an entire expression subtree, while self-determined subexpressions such as concatenations or shifts isolate context), parameter instantiation, and static `generate` elaboration. Prior work (e.g., Desfrene et al.) mechanized bidirectional bit-width typing for a restricted expression fragment, leaving end-to-end verified elaboration into `Typed IR` open.

- **Context-vs.-Self-Determined Coupling:** In IEEE 1800-2023, the width of an expression $e_1 + e_2$ depends both bottom-up on operand widths and top-down on the enclosing assignment left-hand side, whereas operands inside `{e_1, e_2}` or shift right-hand sides reset the context to self-determined. Any naive one-pass typing algorithm fails semantic preservation on nested ternary and shift expressions.
- **Degenerate Widths & Zero-Length Vectors:** Expressions with parameter values $w = 0$, empty `generate` loops, or mixed signed/unsigned comparisons must be explicitly guarded by well-formedness preconditions ($w \ge 1$ for bitvectors, non-empty module port maps).

Primary source open-problem statement: "Building on this separation, our future work aims to gradually replace or validate individual frontend steps above Typed IR using formally verified components for bit width, signedness, and elaboration."

## Sources

- [Cyclith: Importing SystemVerilog RTL into Rocq with Certified Bit-Precise Cycle Semantics (arXiv:2612.49946)](https://arxiv.org/abs/2612.49946)
