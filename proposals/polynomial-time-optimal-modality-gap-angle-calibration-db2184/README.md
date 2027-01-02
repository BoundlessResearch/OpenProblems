# Polynomial-Time Optimal Modality-Gap Angle Calibration Maximizing Top-1 Cross-Modal Retrieval Recall

## Question

Resolve the open problem **Polynomial-Time Optimal Modality-Gap Angle Calibration Maximizing Top-1 Cross-Modal Retrieval Recall** in Information Retrieval — Cross-Modal Retrieval and Modality Gap Calibration. Specifically, prove or disprove the formal proposition `CuratedFormal10Batch753D4D6.Domain5.DB2184_OptimalModalityGapAngleCalibration` specified in the accompanying standalone Lean 4 file `formal.lean` (which defines all underlying discrete models, complexity or correctness predicates, and verified sanity check `sanity_DB2184` in Core Lean 4 with zero third-party dependencies).

## Known

This frontier open problem arises from Congwen Liang, Yaoyu Jiang, Richard McCreadie, Zijun Long (2026-12-20), arXiv:2612.33336v1 [cs.IR], Why Closing the Modality Gap Hurts Cross-Modal Retrieval (https://arxiv.org/abs/2612.33336) in Information Retrieval — Cross-Modal Retrieval and Modality Gap Calibration.

Background from the primary source abstract: Contrary to prevailing belief, a smaller modality gap is not better for cross-modal retrieval. In fact, closing it substantially hurts performance. At first glance, narrowing it seems natural, since cosine ranking suggests pulling queries toward the target modality strengthens alignment. However, this intuition overlooks the harm of hubness, where generic items dominate top results across unrelated queries. Through an exact cosine decomposition, we show why small inter-modal angles let hubs overwhelm true targets. Shrinking $\theta$ between query and collection means injects a query-independent axial bias whose variance scales as $\cos^2\theta$, giving central items a persistent bonus drowning out query-specific signals. Tracing $\theta$ shows aligning text and image means drops T2I Recall@10 (R@10) from 50.94% to 41.36% over 15 settings, yet $\theta=90^\circ$ stays suboptimal as upper-tail distractors shift the optimum across encoders and collections. Furthermore, composed and generative retrieval suffer even more, as encoding reference or synthesized images with the collection encoder collapses $\theta$ to $12^\circ$ to $34^\circ$, often below plain text. We therefore propose Angle-OT, a training-free method steering queries to the optimal angle and calibrating anisotropic covariance via optimal transport, folding both into one query vector without changing encoders or indexes. Across 90 settings, Angle-OT lifts T2I/I2T R@10 by 4.53/2.80 pts, gives 6 to 22 pt gains on composed and generative tasks, and cuts generated top-1% hub share by 64%. Crucially, the same generated images switch from hurting dialogue search by 3.90 pts pre-calibration to adding 4.55 pts even over calibrated text, quadrupling composed-search net gain. Ultimately, our study offers a new paradigm for optimizing cross-modal retrieval. Rather than blindly closing the modality gap, we should calibrate its angle.

Verbatim excerpt from the primary source abstract: "Rather than blindly closing the modality gap, we should calibrate its angle."

## Sources

- [Why Closing the Modality Gap Hurts Cross-Modal Retrieval (arXiv:2612.33336)](https://arxiv.org/abs/2612.33336)
