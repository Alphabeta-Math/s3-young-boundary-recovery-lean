# Sources, status and corrections

## Research question and actual scope

The starting question is how to implement coherent subgroup restriction for a non-normal Young-subgroup interface while retaining encoded quantum information. Ding–Chen–Huang, arXiv:2610.27556v1 (20 October 2026), gives sequential ideal correction for general finite-group interfaces in Appendix E.2, sufficient parallel conditions in Appendix E.1, and identifies fault tolerance/resource analysis as further work in Section VI. A construction specializing their known ideal operation is not a new solution of the full fault-tolerance/parallelization problem.

The project constructs an explicit thirteen-edge microscopic model, a protected code-level instrument, exact operator checks and a scoped heralded fault-detection result. Terminal verifier noise and unrestricted classical fanout faults are separate obligations unless actually proved.

## Consulted primary sources

- Ding, Chen and Huang, Hybrid Lattice Surgery between Smooth Boundaries, https://arxiv.org/abs/2610.27556v1, especially Sections II–IV and Appendices C,E,F.
- Manjunath, Mattei, Tiwari and Ellison, Universal quantum computation with group surface codes, https://arxiv.org/abs/2603.05502v2, especially the physical/code definitions and elementary split/extension operations.
- Ian Xiao, Bimodule String Diagrams and the Generalized Mackey Decomposition, https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean, exact snapshot and used declarations recorded in the dependency ledger.

## Findings ledger

No confirmed literature error was found in the original research sources before the paper was frozen. A later quantum-foundation reference check found one unrelated repeatability side claim with a concrete counterexample; see the dated reference check below. Internal counterexamples to our own candidate protocols are research findings, not defects attributed to the literature.

## Completed English construction

The canonical paper is `english/s3-young-boundary-recovery.pdf`. It proves explicit distance-three endpoint codes, a normalized full-lattice branch identity, the 1/9 parallel heralded specialization, a full instrument completion, and arbitrary one-edge preverification fault detection with trusted terminal checks and reliable classical control. The ideal verifier has a counted implementation; its failed fine records can differ from the abstract joint-projector completion while its all-pass operator is identical. No full noisy-verifier or threshold claim is made.

Independent exact-integer tests reproduce all 279936 input configurations and the claimed branch counts. They do not enumerate arbitrary Kraus operators; those are treated algebraically. The supplied Fourier-state application has success probability 5/54, with input preparation a supplied resource. Prior S3 magic extraction is Huang et al., arXiv:2510.20890v3, Section 6.6.2, equations (6.45)–(6.52).

## Findings and dispositions

Confirmed consulted-literature errors: one later foundation-reference side claim, recorded in [quantum-foundation-reference-check.md](quantum-foundation-reference-check.md), with its exact locator, complete counterexample and correction. It is not used by a project proof. The original research-source assessment found none. Retained and dismissed concerns about this project's candidate routes follow:

- A row-only holonomy encoding has distance one: last-edge translation is a nontrivial logical operator. Replaced by the explicit lattice; not attributed to any source.
- Full prefix basis measurement can concentrate coherent logical data onto one unprotected edge and lose the required redundancy. This does not by itself prove logical dephasing. The actual instrument uses subgroup/coset coarse readout within the protected lattice.
- Original simultaneous coset records cannot always be repaired by fixed gauge corrections for nonnormal H. This excludes that proposed route, not arbitrary parallel protocols. The constructed fast path heralds instead.
- Mixed-code two-edge marginals are not all products. The distance proof establishes logical independence by a potential-domain bijection and rules out off-diagonal transitions by complement connectivity.
- Shared fanout command faults can implement an undetected weight-three logical operation. This is a proved limitation of the stated controller model, not covered by its single-data-edge certificate.
- The two parabolic double-coset sectors do not equal three right-coset outcomes. The explicit refinement contains a necessary frame correction.
- Adjoint comparisons require coefficient conjugation and the correct translation side/boundary identification. The physical composite uses explicit up-dots and independently defined Hilbert adjoints. The convention note in `research/diagram-adjoint-conventions.md` gives a left/right counterexample and the faithful same-side interpretation; no error in Xiao’s theory is asserted.

Full third-party article snapshots remain in ignored local cache, not redistributed as project-authored research. Bibliographic versions, reading limits and hashes are retained in the research reports. Compatible selected owner Lean sources are attributed in `vendor/mackey-core/README.md`; their actual import probe succeeds without rebuilding upstream. That supplier check is not completion of this project's new formal proofs.

## Owner clarification on the quantum-mechanical foundation

The owner requested explicit quantum-mechanics postulates and relevant physicslib use during formalization. See [quantum-foundations-direction.md](quantum-foundations-direction.md). A minimal compatibility port of established Physlib Kraus-channel proofs passed actual compilation and a separate seven-declaration standard-axiom import audit. Appendix A states the adopted model and its two results were included in the reviewed inventory. Both the finite quantum-operations theorem and the actual physical-instrument connection have now passed individual Lean compilation and recursive standard-axiom checks; the corresponding source-bound receipts are in evidence/. The Born rule remains an adopted physical postulate. No existing mathematical endpoint was weakened or changed.

The later [foundation-reference check](quantum-foundation-reference-check.md)
records the standard source for these postulates, precise reading limits,
the unrelated repeatability counterexample, and two unconfirmed extraction
concerns. None changes an article statement or supplies an unproved premise.
