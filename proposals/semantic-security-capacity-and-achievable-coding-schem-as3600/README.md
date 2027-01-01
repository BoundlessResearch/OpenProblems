# Semantic Security Capacity and Achievable Coding Schemes for Over-The-Air Computation Under Passive Eavesdropping

## Question

Consider $K$ distributed transmitters holding private real-valued sensor readings or federated-learning gradient coordinates $x_1, \dots, x_K$ communicating simultaneously over a noisy Gaussian multiple-access wiretap channel so that a legitimate fusion center computes the arithmetic average $\frac{1}{K} \sum_{k=1}^K x_k$ via over-the-air (OTA) analog/coded superposition while a passive eavesdropper observes a degraded or correlated channel output. Frey, Bjelakovic, and Stanczak (arXiv:2001.03174v5) construct a friendly-jamming OTA computation scheme using channel resolvability and compound-channel coding that guarantees a positive lower bound on the eavesdropper's mean square error (MSE), while leaving operationally stronger information-theoretic secrecy unresolved. Characterize the achievable computation-rate and distortion region for OTA function computation under semantic security (vanishing mutual information or total-variation distinguishing advantage over arbitrary source distributions, rather than only MSE lower bounds), and determine whether positive semantic-security computation rates are achievable without requiring the legitimate receiver to enjoy a strictly stronger jammer-to-signal ratio than the eavesdropper.

## Known

Over-the-air computation accelerates distributed federated learning and large-scale scientific sensor aggregation by exploiting waveform superposition, but MSE-based secrecy can still leak sensitive distributional or tail properties of individual inputs. Frey, Bjelakovic, and Stanczak (arXiv:2001.03174v5, Mar 2024) establish MSE secrecy via friendly jamming, explicitly leaving semantic-security guarantees for OTA computation open.

As stated in the primary source: "The derived secrecy guarantee translates to a lower bound on the eavesdropper's mean square error while the question of how to provide operationally more significant guarantees such as semantic security remains open for future work."

## Sources

- [Towards Secure Over-The-Air Computation (arXiv:2001.03174)](https://arxiv.org/abs/2001.03174)
