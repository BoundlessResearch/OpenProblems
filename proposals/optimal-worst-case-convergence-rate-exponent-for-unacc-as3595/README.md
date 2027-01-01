# Optimal Worst-Case Convergence Rate Exponent for Unaccelerated Long-Step Gradient Descent on Smooth Convex Functions

## Question

Consider minimizing an $L$-smooth convex function $f : \mathbb{R}^d \to \mathbb{R}$ using plain (momentum-free) gradient descent $x_{t+1} = x_t - h_t \nabla f(x_t)$ for $t = 0, \dots, T-1$ with a deterministic horizon-dependent stepsize schedule $h = (h_0, \dots, h_{T-1}) \in \mathbb{R}_{>0}^T$ that may exceed the classical $2/L$ stability threshold (long steps). Grimmer, Shu, and Wang (arXiv:2309.09961v2) prove an $O(1/T^{1.0564})$ worst-case objective-gap convergence rate via nonconstant long stepsizes, and subsequent silver-stepsize schedules (Altschuler and Parrilo) achieve $O(1/T^{\log_2(1+\sqrt{2})}) \approx O(1/T^{1.2716})$, surpassing the $O(1/T^{1.178})$ conjecture of Das Gupta et al. Nevertheless, whether momentum-free gradient descent can attain the optimal Nesterov accelerated rate $O(1/T^2)$ remains unresolved. Determine the exact supremum exponent $p^* \in [\log_2(1+\sqrt{2}), 2]$ such that for every $T \ge 1$ there exists a stepsize schedule $h \in \mathbb{R}_{>0}^T$ guaranteeing $f(x_T) - f(x^*) = O(L \|x_0 - x^*\|^2 / T^{p^*})$ uniformly over all dimensions $d$ and $L$-smooth convex functions $f$, and prove either an $O(1/T^2)$ long-step schedule or a strict separation $p^* < 2$.

## Known

Long-step schedules for plain gradient descent reveal that memoryless first-order methods can beat the classical $O(1/T)$ barrier without momentum, directly impacting large-scale scientific computing and neural-network learning-rate schedules. Grimmer, Shu, and Wang (arXiv:2309.09961v2, Sep 2023) leave open whether long-step gradient descent can match the optimal $O(1/T^2)$ rate of accelerated first-order methods.

As stated in the primary source: "It remains open if one can achieve the O(1/T^{1.178}) rate conjectured by Das Gupta et. al. [2] or the optimal gradient method rate of O(1/T^2)."

## Sources

- [Accelerated Gradient Descent via Long Steps (arXiv:2309.09961)](https://arxiv.org/abs/2309.09961)
