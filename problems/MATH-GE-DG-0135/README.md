# Maximal packing of seven congruent regular spherical triangles: is $\theta^*(7)=90^\circ$?

## Question

A regular spherical triangle of interior angle $\theta\in(60^\circ,120^\circ)$ has edge-arc $a\in(0,2\pi/3)$ related by $\cos a = \cos\theta / (1 - \cos\theta)$ (with $\theta = 90^\circ \iff a = \pi/2$), determined by three unit vertices on $S^2$ with pairwise spherical distance $a$. A packing of $N$ such congruent triangles is a placement with pairwise-disjoint open interiors. Let $\theta^*(N)$ (equivalently edge-arc supremum $a^*(N)$) be the supremum of interior angles (edge-arcs) for which $N$ triangles pack. Eight triangles of interior angle $\theta=90^\circ$ (edge-arc $a=\pi/2$) tile $S^2$ as the regular octahedron, so deleting one face packs seven at $\theta=90^\circ$ ($a=\pi/2$). Is $\theta^*(7)=90^\circ$ (equivalently $a^*(7)=\pi/2$), i.e., does no packing of seven congruent regular spherical triangles exist for any edge-arc $a\in(\pi/2,2\pi/3)$?

## Known

Joel Hass and Roger Schlafly (*Maximal Polygonal Packings on the Sphere*, `arXiv:2612.01131v1`, December 1, 2026, Section 5.5) state Conjecture 5.12 verbatim: "$\theta^*(7)=90^\circ$. Moreover, every maximal packing of seven triangles is, after a rotation of the sphere, four triangles tiling one hemisphere and three triangles in the opposite hemisphere, as in the octahedron minus one face." The $\theta=90^\circ$ ($a=\pi/2$) packing is an established lower bound; maximality (non-existence for $a\in(\pi/2,2\pi/3)$) is open, and the paper notes verbatim: "Neither part of Conjecture 5.12 is proved, and neither is a Lean theorem." Note that `Statement.lean` (`Goal`) formalizes the extremal-value part ($\theta^*(7)=90^\circ$, equivalently $a^*(7)=\pi/2$) via edge-arc $a\in(0,2\pi/3)$ and omits the second structural-uniqueness clause (which holds only up to motions of the three triangles inside the incomplete hemisphere). The source is brand new (December 2026); related density bounds (arXiv:2604.21451) do not settle the seven-triangle case.

## Sources

- [Maximal Polygonal Packings on the Sphere](https://arxiv.org/abs/2612.01131)
