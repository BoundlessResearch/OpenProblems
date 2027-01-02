# Predictable Inter-Task Communication and Worst-Case Latency Bounds for Asynchronous GPU-Resident Real-Time Loops

## Question

Consider a real-time system modeled as a directed acyclic task graph $G = (V, E)$ with $V = V_{\text{GPU}} \sqcup V_{\text{CPU}}$. Each GPU-resident task $\tau_i \in V_{\text{GPU}}$ runs as a non-preemptive persistent kernel pinned to a disjoint SM partition of size $m_i \ge 1$ ($\sum_{i \in V_{\text{GPU}}} m_i \le M_{\text{SM}}$), triggered asynchronously with minimum inter-arrival time $T_i > 0$, worst-case compute execution time $C_i(m_i) > 0$, and relative deadline $D_i \le T_i$.

Each directed edge $e = (\tau_i, \tau_j) \in E$ represents a bounded-buffer lock-free producer-consumer channel of capacity $K_e \ge 1$ frames communicating payload size $S_e$ bytes over a shared GPU L2/HBM fabric (or host-device PCIe/C2C interconnect for cross-domain edges) with total memory bandwidth $B_{\text{mem}}$ and atomic-fence coherence latency $\delta_{\text{sync}} > 0$. Under a GPU weak memory consistency model (acquire/release scope `device` vs. `system`), active polling by $\tau_j$ on channel $e$ injects memory-bus contention traffic $r_{\text{poll}}(e)$ that interferes with concurrent compute memory transactions of all other tasks $\tau_k \in V_{\text{GPU}}$.

For any communication protocol $\mathcal{P}$ (specifying ring-buffer layout, backoff/polling interval $\Delta_e$, fence scope, and non-blocking overwrite vs. backpressure semantics), let $R_i(\mathcal{P})$ denote the end-to-end WCRT along every source-to-sink path $p = (\tau_{i_1}, \dots, \tau_{i_h})$ in $G$.

**Open Problem (`AR1736`)**:
1. **Tight Contention-Aware WCRT Analysis**: Formulate an exact (or provably tight) schedulability and end-to-end WCRT bound $R_{\text{path}}(\mathcal{P})$ for asynchronous multi-rate GPU-resident DAGs communicating via device/system-scope lock-free channels, explicitly accounting for polling-induced L2/HBM bandwidth interference and weak-memory visibility delays $\delta_{\text{sync}}$.
2. **Optimal Polling-vs-Latency Co-Design**: Prove tight lower bounds on the minimum achievable end-to-end reaction latency (sensor-to-actuator age) as a function of polling backoff $\Delta_e$ and shared memory bandwidth $B_{\text{mem}}$, and design a provably starvation-free, deadlock-free synchronization protocol $\mathcal{P}^*$ that avoids busy-wait bus saturation without reintroducing host CPU interrupts.
3. **Heterogeneous GPU-CPU Boundary Predictability**: Establish necessary and sufficient buffer-sizing conditions $K_e^*$ for cross-domain edges between asynchronous GPU-resident loops and preemptive real-time CPU tasks (e.g., SCHED\_DEADLINE) guaranteeing zero frame drops and bounded data-age latency under worst-case PCIe/C2C DMA contention.

## Known

Closed-loop real-time sensor processing pipelines (surgical robotics, autonomous vehicles, industrial inspection) increasingly run high-bandwidth inference on GPUs while relying on a host CPU to poll I/O, launch CUDA kernels, and commit actuation -- exposing tail latency to OS scheduler jitter, interrupts, and driver overheads. Sinha et al. [arXiv:2610.13809] introduce **GPU-resident Execution** inside NVIDIA Holoscan, keeping sensor I/O and compute inside long-lived device-resident loops pinned to disjoint streaming multiprocessor (SM) partitions with zero host wakeups.

However, their execution model assumes independent periodic/asynchronous tasks running on disjoint SM partitions and does not define predictable inter-task communication or synchronization between distinct GPU-resident tasks (or between GPU-resident tasks and asynchronous host CPU tasks) over shared L2/HBM and PCIe/NVLink memory hierarchies. Designing lock-free, starvation-free communication primitives with provable end-to-end worst-case response-time (WCRT) bounds across asynchronous GPU-resident DAGs remains open.

Primary source open-problem statement: "Designing and analyzing predictable communication among such asynchronous tasks remains future work."

## Sources

- [GPU-resident Execution for Timing-predictable Sensor Processing Systems (arXiv:2610.13809)](https://arxiv.org/abs/2610.13809)
