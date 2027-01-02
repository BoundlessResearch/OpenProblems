# Rate-Distortion-Latency Frontier for Vector-Quantized Dynamic 3D Gaussian Splatting with Reference-Image Color Restoration

## Question

Motivated by CAGS (Yin et al., ACM SIGGRAPH 2026, arXiv:2605.09279v1), which enables bandwidth-adaptive volumetric video streaming of dynamic 3D Gaussian Splatting (3DGS) scenes by splitting total bitrate $R = R_{\mathrm{geom}} + R_{\mathrm{VQ}} + R_{\mathrm{ref}}$ between geometry/covariance parameters, vector-quantized (VQ) spherical-harmonic color attributes forming scalable Levels of Detail (LoDs), and server-rendered low-resolution 2D reference images used by the client for color restoration (yielding 5 to 20 dB PSNR gains under fluctuating bandwidth), analyze the joint rate-distortion-latency tradeoff under a stochastic viewport trajectory and time-varying channel capacity $B_t$. Characterize the optimal bit-allocation rule $(R_{\mathrm{geom}}^*, R_{\mathrm{VQ}}^*, R_{\mathrm{ref}}^*)$ that minimizes worst-case or expected multi-view rendered distortion $D(\hat{I}_v, I_v)$ subject to an end-to-end streaming latency cap $\Delta_{\max}$ and bounded client restoration compute, and determine the exact bandwidth-and-parallax regime in which hybrid VQ-plus-reference-image streaming strictly dominates pure 3DGS attribute coding.

## Known

Theoretical rate-distortion-latency bounds for hybrid 3DGS plus 2D reference-view coding guide next-generation volumetric telepresence, scientific visualization streaming, and remote robotic teleoperation over variable networks.

## Sources

- [CAGS: Color-Adaptive Volumetric Video Streaming with Dynamic 3D Gaussian Splatting (arXiv:2605.09279)](https://arxiv.org/abs/2605.09279)
