# Tight Dimension-Dependent Sample Complexity Bounds for Learning-Based Collision Detection in High-DOF Configuration Spaces Beyond Kernel SVMs

## Question

In robot motion planning over a $d$-dimensional configuration space $\mathcal{C} = \mathcal{C}_{\mathrm{free}} \cup \mathcal{C}_{\mathrm{obs}}$ with workspace obstacle geometry and configuration-space clearance parameter $\delta > 0$, learning-based collision detectors train a binary classifier from labeled collision checks to certify whether query configurations lie in $\mathcal{C}_{\mathrm{free}}$. Tubul, Tamar, Solovey, and Salzman (arXiv:2502.04170v1, Feb 2025) prove the first sample complexity upper bounds for kernel Support Vector Machine (SVM) collision detectors directly in terms of configuration-space clearance by relating clearance to feature-space margin. Establish matching (up to logarithmic factors) upper and information-theoretic lower bounds on the sample complexity $N(d, \delta, \epsilon, \gamma)$ required to achieve classification error at most $\epsilon$ with confidence $1 - \gamma$ over $\mathcal{C} \subset \mathbb{R}^d$ (or articulated Lie-group spaces such as $\mathrm{SE}(3) \times \mathbb{T}^{d-6}$) when (a) using deep neural network collision checkers instead of fixed-kernel SVMs, and (b) allowing active or adaptive query sampling near the obstacle boundary $\mathrm{bd}(\mathcal{C}_{\mathrm{free}})$, and determine whether active learning can provably break the exponential-in-$d$ clearance scaling barrier for piecewise-algebraic robot-obstacle boundaries.

## Known

Learning-based collision detection accelerates high-DOF motion planning by orders of magnitude, but safety-critical deployment requires rigorous finite-sample error guarantees tied to geometric clearance. Tubul et al. (arXiv:2502.04170v1) establish clearance-based SVM sample complexity upper bounds, leaving minimax lower bounds, deep-network feature-learning guarantees, and adaptive boundary-sampling speedups open.

## Sources

- [From Configuration-Space Clearance to Feature-Space Margin: Sample Complexity in Learning-Based Collision Detection (arXiv:2502.04170)](https://arxiv.org/abs/2502.04170)
