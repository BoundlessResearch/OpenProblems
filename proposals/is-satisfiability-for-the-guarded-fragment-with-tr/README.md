# Is satisfiability for the guarded fragment with transitive guards and constants decidable?

## Question

The guarded fragment with transitive guards ($\mathrm{GF+TG}$, as defined in Section II of Kieroński and Rudolph, `arXiv:2101.08377v2`) is the guarded fragment of first-order logic **with equality** over a relational signature (no function symbols of positive arity), extended with distinguished binary transitive relation symbols $T_k$ that may occur only inside guard atoms. Adding individual constant symbols (which may occur freely in atoms, including inside transitive guard atoms such as $T_k(c, x)$ or $T_k(x, c)$) yields $\mathrm{GF+TG}$ with constants.

Because logics with transitive guards lack the finite model property, general satisfiability and finite satisfiability are distinct problems. Are the **general satisfiability** problem and the **finite satisfiability** problem for $\mathrm{GF+TG}$ with constants decidable? *(Note: Kieroński and Rudolph's open problem asks this for both $\mathrm{GF+TG}$ and $\mathrm{GFU+TG}$; this proposal focuses on $\mathrm{GF+TG}$.)*

## Known

Emanuel Kieroński and Sebastian Rudolph ("Finite Model Theory of the Triguarded Fragment and Related Logics", LICS 2021, pp. 1–13, doi:10.1109/LICS52264.2021.9470734; arXiv:2101.08377v2, Conclusion, Section V) prove $\mathsf{2ExpTime}$-completeness for **finite satisfiability** of constant-free $\mathrm{GF+TG}$ (with equality) and $\mathrm{TGF+TG}$ (without equality), complementing Wiesław Szwast and Lidia Tendera (*Ann. Pure Appl. Log.* 128:227–276, 2004, doi:10.1016/j.apal.2004.01.003), who proved $\mathsf{2ExpTime}$-completeness for **general satisfiability** of constant-free $\mathrm{GF+TG}$ (with equality).

In the Conclusion (Section V of `arXiv:2101.08377v2`), Kieroński and Rudolph state verbatim: *"As a central open problem, it remains to clarify the decidability status of GF+TG and GFU+TG in the presence of constants."* The immediately following sentence reads verbatim: *"We assume the resulting fragments will still be decidable."* Note by contrast that Kieroński and Malinowski ("The Triguarded Fragment with Transitivity", LPAR 2020, EPiC Vol. 73, pp. 334–353) prove $\mathsf{2ExpTime}$-completeness for constant-free equality-free $\mathrm{TGF+TG}$ general satisfiability (and discuss extending their method to constants for transitive-guard-free $\mathrm{TGF}$/$\mathrm{GFU}$, while leaving $\mathrm{TGF+TG}$ with constants open), whereas decidability of $\mathrm{GF+TG}$ (with equality) and $\mathrm{GFU+TG}$ with constants remains open.

Checks across 2025–2026 literature (`arXiv:2601.05247v2`, `arXiv:2608.02013`, `LIPIcs.LICS.2026.44`, `LIPIcs.LICS.2026.43`, `arXiv:2509.09218`, Marzec & Tendera *JLC* 2026, `arXiv:2610.19943`, `arXiv:2612.14839v1`) confirm no resolution through December 2026. Distinct from site entries `CS-E-DB-0025` and `CS-F-LOG-0120`.

## Sources

- [Finite Model Theory of the Triguarded Fragment and Related Logics (arXiv:2101.08377)](https://arxiv.org/abs/2101.08377)
- [LICS 2021 Proceedings (pp. 1–13, doi:10.1109/LICS52264.2021.9470734)](https://doi.org/10.1109/LICS52264.2021.9470734)
- [Szwast & Tendera, The guarded fragment with transitive guards (APAL 128:227–276, 2004)](https://doi.org/10.1016/j.apal.2004.01.003)
- [Kieroński & Malinowski, The Triguarded Fragment with Transitivity (LPAR 2020, EPiC Vol. 73)](https://doi.org/10.29007/z359)
