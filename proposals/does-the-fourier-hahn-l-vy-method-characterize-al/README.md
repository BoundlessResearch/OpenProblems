# Does the Fourier–Hahn–Lévy method characterize all tractable integer turnstile $f$-moments (Pettie–Wang Conjecture 1)?

## Question

For $f:\mathbb{Z}\to\mathbb{R}_{\ge 0}$ with $f(0)=0$, say $f$ is tractable ($f\in\mathcal{T}[\mathbb{Z}]$) if for every $\varepsilon\in(0,1]$ and $n\ge 2$ there is a randomized turnstile streaming sketch using $\mathrm{poly}(\varepsilon^{-1},\log n)$ bits that $(1\pm\varepsilon)$-approximates the $f$-moment $\sum_{v\in[n]}f(x(v))$ with probability at least $2/3$ whenever $\lVert x\rVert_\infty<n$. A function $g$ is Lévy–Khintchine-representable if $g(x)=Ax^2+\int_{(0,\infty)}(1-\cos(xs))\,\nu(ds)$ for some $A\ge 0$ and measure $\nu$ with $\int_{(0,\infty)}\min(s^2,1)\,\nu(ds)<\infty$. Is every tractable $f$ approximable on $\{-n,\dots,n\}$ to within $(1\pm\varepsilon)$ by a difference $g^+-g^-$ of two representable functions with multiplicative cancellation overhead $g^+(x)+g^-(x)\le O(\mathrm{poly}(\varepsilon^{-1},\log n))\cdot f(x)$?

## Known

Classifying tractable $f$-moments is an open program since Alon–Matias–Szegedy (1999), Indyk (2006), Braverman–Ostrovsky (STOC 2010) and Braverman–Chestnut–Woodruff–Yang (STOC 2016), who left "nearly periodic" functions unclassified. Seth Pettie and Dingyu Wang, "A Unified Construction of Streaming Sketches via the Lévy-Khintchine Representation Theorem" (ITCS 2025; full version arXiv:2410.17426v4, April 2026), introduce the Lévy-Tower sketch and prove that every Lévy–Khintchine-representable function is tractable (the converse direction), and show via their "0-1-5" example that some tractable functions are not directly representable but are a difference of two representable functions with polylogarithmic cancellation overhead (the Fourier–Hahn–Lévy method). Section 8.1, Conjecture 1, conjectures this captures every tractable function: "We conjecture that the set of tractable functions can be characterized using the Lévy-Khintchine representation theorem via what we called the Fourier-Hahn-Lévy method." Lemma 12 shows the naive single-function Lévy–Khintchine characterization is false, so the difference form is essential. No 2025–2026 resolution has appeared.

## Sources

- [A Unified Construction of Streaming Sketches via the Levy-Khintchine Representation Theorem](https://arxiv.org/abs/2410.17426)
