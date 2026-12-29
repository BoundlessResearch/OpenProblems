# Basis-Independent Sparsity Lower Bounds for Probabilistic Polynomials Computing Orthogonal Vectors

## Question

Let $R$ be a finite commutative ring and consider probabilistic polynomials over $R$ computing the Orthogonal Vectors function $\mathrm{OV}_c$ on two sets of $n$ Boolean vectors of dimension $d = c(n) \log n$ with error at most $1/4$. In Alman, Chattopadhyay, and Williams (ITCS 2025, Theorem 1), super-polynomial sparsity lower bounds are proved under the standard representation where $\mathrm{false} = 0 \in R$ and $\mathrm{true}$ is any nonzero element of $R$.

Can one prove a **basis-independent** sparsity lower bound for probabilistic polynomials over $R$ computing $\mathrm{OV}_c$—where $\mathrm{false}$ can correspond to *any* element $a \in R$ and $\mathrm{true}$ to any distinct element $b \in R \setminus \{a\}$?

## Known

- Alman, Chattopadhyay, and Williams (ITCS 2025) proved sparsity lower bounds of $n^{\Omega(\log c(n))}$ for probabilistic polynomials over commutative rings of size $|R| \le 2^{n^{1/2-\varepsilon}}$ computing $\mathrm{OV}_c$ when $\mathrm{false}$ is represented by $0 \in R$.
- In Section 1 (p. 3:3), the authors explicitly note: *"We leave open the problem of proving a 'basis independent' lower bound (where false can correspond to any value in $R$). A General Lower Bound for AND and OR: Our main technical tool is a general (basis independent) lower bound for probabilistic polynomials representing the AND and OR functions, which is also of independent interest."*
- While their technical lower bound for $\mathrm{AND}$ and $\mathrm{OR}$ is basis-independent, lifting that basis-independence to $\mathrm{OV}_c$ remains open.

## Sources

- Josh Alman, Arkadev Chattopadhyay, and Ryan Williams, *Sparsity Lower Bounds for Probabilistic Polynomials*, ITCS 2025, LIPIcs Vol. 325, Article 3, pp. 3:1–3:25 ([PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol325-itcs2025/LIPIcs.ITCS.2025.3/LIPIcs.ITCS.2025.3.pdf)).
