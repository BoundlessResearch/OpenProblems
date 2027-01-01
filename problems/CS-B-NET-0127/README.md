# Minimum Instruction-Count and Table-Free Register-Shuffling Lower Bounds for Branchless IPv4/IPv6 Parsing on 128-Bit SIMD (ARM NEON) Architectures

## Question

Consider a 128-bit SIMD machine model $\mathcal{M}_{128}$ (abstracting ARM64 NEON) operating on 16-byte registers $R_0, \dots, R_{31}$ with standard constant-latency instructions: byte-wise arithmetic/comparison, bitmask extraction, 16-byte lane shifts, and 64-byte in-register byte-table lookup (`vtbl4` mapping a 16-byte index vector through 4 source registers) -- with **zero data-dependent branches** and **zero RAM lookup tables** (table-free register-only execution, or bounded $O(1)$ register-resident constants).

An IPv6 parser in $\mathcal{M}_{128}$ takes an ASCII byte string $s \in \Sigma^{\le 45}$ loaded across three 128-bit registers $(X_0, X_1, X_2)$ and must either:
1. output the exact 128-bit big-endian binary address $a(s) \in \{0, 1\}^{128}$ if $s$ conforms strictly to RFC 4291 / RFC 5952 grammar (covering standard 8-hextet form, single `::` zero-compression, and embedded IPv4-mapped suffix `a.b.c.d` with no leading zeros or malformed delimiters), or
2. return an exact rejection flag `INVALID` on every syntactically malformed input.

**Open Questions:**
1. **Tight Instruction-Count and Critical-Path Depth Lower Bounds on $\mathcal{M}_{128}$:** Prove tight upper and lower bounds on the minimum instruction count $I^*_{\mathrm{IPv6}}(\mathcal{M}_{128})$ and minimum critical-path dependency depth $D^*_{\mathrm{IPv6}}(\mathcal{M}_{128})$ required for a **table-free, branchless, RFC-exact** IPv6 parser across three 128-bit NEON registers, and determine the exact separation factor relative to 512-bit SIMD with native byte compaction (`vpcompressb`).
2. **Optimal Multi-Register Cross-Boundary Compaction Without Byte-Compress:** Given a 45-byte string split across three 16-byte registers where valid hex digits and delimiters (`:` and `.`) occupy arbitrary positions, design a provably minimal-instruction branchless cross-register byte-compaction and hextet-alignment network using only 16-byte shuffles (`vqtbl4q_u8`/`vqtbx4q_u8`), proving whether sub-linear register-pressure scaling is achievable across all three IPv6 grammar branches (standard, `::`-compressed, and IPv4-embedded).

## Known

Converting textual IPv4 (up to 15 bytes) and IPv6 (up to 45 bytes, including `::` zero-compression and embedded IPv4 literals) strings into binary network addresses lies on the hot path of routers, firewalls, DNS/HTTP servers, log analyzers, and URL parsers (such as Node.js's `ada` library). In arXiv:2612.49220, Lemire and Nizipli design branchless AVX-512 kernels that parse IPv4 and IPv6 addresses an order of magnitude faster than standard `inet_pton` while retiring 6x fewer instructions, leveraging 64-byte registers, byte-granularity compress (`vpcompressb`), and 128-entry two-register byte permutes (`vpermi2b`).

However, cloud servers and network appliances increasingly run on ARM64 processors equipped with 128-bit NEON SIMD (or SVE/SVE2 lacking byte-granularity `compact` prior to SVE2.2). On 128-bit NEON, a 45-byte IPv6 string spans three 16-byte registers, byte-level compaction is absent, and each 128-entry lookup requires multiple 64-entry table instructions (`vqtbl4q_u8`/`vqtbx4q_u8`) or arithmetic emulation without introducing large memory lookup tables. As the authors explicitly state in Section 7:
> "We leave the design and measurement of NEON kernels to future work."

- **Primary Source Confirmation**: arXiv:2612.49220 (2026-12-30) develops AVX-512 IPv4/IPv6 kernels, notes the three-register and missing-byte-compaction obstacles on ARM NEON, and explicitly leaves the design and measurement of NEON kernels to future work.
- **Openness Check (through 2026-12-31)**: Prior SIMD parsing work (simdjson, Lemire-Langdale UTF-8/JSON, AVX-512 IP parsing) does not establish tight table-free instruction-count or critical-path lower bounds for RFC-exact 45-byte IPv6 parsing across three 128-bit NEON registers.

## Sources

- [Parsing IP Addresses with AVX-512 (arXiv:2612.49220)](https://arxiv.org/abs/2612.49220)
