## Abstract

We construct a heralded boundary-restriction instrument on thirteen six-level quantum systems, from an encoded S₃ register to an encoded qubit associated with the Young subgroup H = ⟨(12)⟩. Xiao's bimodule string diagrams identify the coherent coset maps through dot, split and trace operations; the parabolic double-coset decomposition gives two Mackey sectors, which we explicitly refine into three measurement outcomes. The English paper proves the exact encoded branch identity, state-independent ideal success probability 1/9, distance three for both endpoint codes, and a conditional certificate for one local fault before trusted terminal checks. It supplies an explicit ideal verifier and resource counts. Robustness to faulty terminal checks and a fault-tolerance threshold remain outside this construction.

## AI usage disclaimer

All proof ideas are generated with the assistance of Codex and GPT-6.1 Sol, using theories developed in Bimodule String Diagrams and the Generalized Mackey Decomposition.

Theory and Lean source: [Ian Xiao, *Bimodule String Diagrams and the Generalized Mackey Decomposition*](https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean).

✓ **Lean verified.**

## Paper and quantum foundations

[English PDF](english/s3-young-boundary-recovery.pdf) · [LaTeX source](english/s3-young-boundary-recovery.tex).

Appendix A states the adopted finite-dimensional quantum-mechanical postulates: tensor composition, positive trace-one density operators, unitary evolution with ancillas, and the Born/Kraus measurement rule. It proves the channel and outcome-normalization consequences and connects them to the constructed physical instrument.

The project reuses a [source-attributed Physicslib compatibility port](vendor/physlib-compat/README.md). Its [Kraus proofs](Proofs/PhyslibCompat/Kraus.lean) and the article's [finite quantum-operations theorem](Proofs/FiniteKrausQuantumOperations.lean) have passed Lean compilation and standard-axiom checks. The complete upstream Physicslib package uses a different toolchain; the exact adaptation and checks are recorded in the repository. Every reviewed result has passed independent Lean compilation and the standard-axiom audit. The repository retains the checked dependencies and source receipts. See the [verification and source audit](source/final-verification-and-integrity.md) for the exact scope and import-composition limitation.
