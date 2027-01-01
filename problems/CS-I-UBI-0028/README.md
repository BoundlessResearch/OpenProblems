# Identifiability and Generalization Bounds for Unfolded Convolutional Sparse Coding in Wearable PPG Motion Artifact Removal

## Question

In continuous wearable cardiac monitoring, an observed photoplethysmography (PPG) time series is modeled as $y = x_{\mathrm{ppg}} + n_{\mathrm{ma}} + \varepsilon$, where $x_{\mathrm{ppg}} = \sum_{m=1}^{M} d_m * z_m$ is a shift-invariant convolutional sparse representation over a dictionary of $M$ morphological kernels $\{d_m\}_{m=1}^M$ and sparse pulse activation maps $\{z_m\}_{m=1}^M$, and $n_{\mathrm{ma}}$ is a severe non-stationary motion artifact during daily activities. Basso et al. (arXiv:2508.10805v1) unfold iterative convolutional sparse coding into an interpretable deep network trained on PulseDB with synthetic motion artifacts, improving synthetic SNR from $-7.07\,\mathrm{dB}$ to $11.23\,\mathrm{dB}$ and reducing heart-rate MAE by 55% (and 23% on real-world PPG-DaLiA). Yet theoretical guarantees for finite-depth unfolded convolutional sparse coders under strong real-world motion-artifact distribution shift remain lacking. Establish necessary and sufficient coherence, stripe-sparsity, and kernel-identifiability conditions under which a $K$-layer unfolded convolutional sparse coding network provably separates quasi-periodic PPG morphology from structured non-stationary motion artifacts, together with finite-sample generalization bounds quantifying the synthetic-to-real SNR and heart-rate estimation error gap as a function of depth $K$, dictionary size $M$, and artifact spectral overlap.

## Known

Wearable health monitoring demands both high accuracy under severe daily-life motion artifacts and clinical interpretability of reconstructed pulse waveforms. Grounded in Basso et al. (arXiv:2508.10805v1), this problem bridges algorithm unfolding, convolutional dictionary identifiability, and robust biomedical signal processing in ubiquitous computing.

## Sources

- [Reduction of motion artifacts from photoplethysmography signals using learned convolutional sparse coding (arXiv:2508.10805)](https://arxiv.org/abs/2508.10805)
