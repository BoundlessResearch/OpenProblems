# CS-H-CI-0030 · Estimating sharp bounds for principal effects

[Catalogue F10](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0030.json)
asks for sharp, estimable bounds and their rate without principal ignorability.
The statement treats binary selection and a binary outcome recorded on selection.
It allows arbitrary dependence between the two potential records.

## Observation and target

Each unit is assigned independently to control or treatment with probability
one half. A selected control is marked when its outcome equals zero. A
selected treatment is marked when its outcome equals one. Each arm stores
the joint probabilities of selected marked and selected unmarked records
conditional on that assignment. The remaining probability is nonselection.

The latent table couples the two three-valued records. In its selected by
selected block, adding the conditional mark rates and subtracting one gives
the treatment minus control mean outcome. This block must have positive
mass. The group may be defined by any designated intermediate value in each
arm via recoding selection. The sampling model observes the recoded records.

## Results

- The identified set is nonempty and equals the displayed closed interval
  in Statement.lean. The supporting proof constructs a full joint table for
  every value. It includes structural zeros and margins permitting arbitrarily
  small positive overlap.
- Let g be the sum of the two selection rates minus one. With g at least a
  known positive κ, the squared risk for estimating both endpoints has order
  min(1,1/(n κ²)). Risk is the maximum of the two endpoint mean squared errors.
  The lower bound varies a selection probability near the boundary.
- At κ = 0 even the class with g nonnegative has a constant worst-case lower
  bound for every n. This is a uniform claim. Fixed positive g still allows
  consistent estimation.

The estimation class bounds overlap through observable margins. It does
not impose additional restrictions on the latent coupling. General continuous
outcomes, covariate adjustment and nonrandom assignment remain outside scope.

## Prior work and attribution

Sharp bounds have been studied in more general outcome models. The focus
here is the dependence of finite-sample endpoint risk on guaranteed overlap.

- Ding and Lu, [Principal stratification analysis using principal scores](https://arxiv.org/abs/1602.01196).
- Chen, Cui and Yang, [A unified framework for bounding causal effects on the always-survivor and other populations](https://arxiv.org/abs/2403.13398).
- Chen, Harhay and Li, [Beyond principal ignorability](https://arxiv.org/abs/2606.01669).

Bin Huang (@benny108), assisted by OpenAI Codex in derivation, formalization,
verification, writing and submission. The supporting file reuses the author's
finite product overlap and moment arguments from CS-H-CI-0060.
