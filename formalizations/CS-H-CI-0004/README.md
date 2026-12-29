# CS-H-CI-0004 — finite channels and affine statistical families

Bin Huang (@benny108), assisted by OpenAI Codex.

[DRG-1](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0004.json)
asks for sufficient conditions for transferring a minimax rate.
This partial specialization assumes independent observations on a known
one-dimensional affine path and any known finite channel. The coefficient
of the path parameter in a linear target may be zero.

## Result

The full and observed experiments obey the same finite-sample risk
inequalities with their respective score second moments at the baseline.
Writing I and J for these moments, J is at most I. For I positive, the
effective sample size is n times J/I in full-record units. A retained
fraction bounded away from zero suffices for rate inheritance.

The rational test disappears detects complete loss of information.
That case has minimax risk c squared for the target b+c*t. The separate
criterion for absence of a positive risk lower bound is c=0. Selective
nonresponse includes the information carried by the missing symbol.
The paper illustrates this with binary evaluation scores.

## Prior work and scope

See [Pollard](https://arxiv.org/abs/1107.3797) on Fisher information and
[Polyanskiy, Suresh and Wu](https://arxiv.org/abs/1702.05574) on population
recovery. The proof reuses finite product inequalities from my
CS-H-CI-0078 work. It does not establish a general transfer result for
nonparametric missingness, interval censoring or diffusion processes.
