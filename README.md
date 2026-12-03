# Heralded boundary restriction on a thirteen-edge S3 quantum code

[English paper (PDF)](english/s3-young-boundary-recovery.pdf) · [LaTeX source](english/s3-young-boundary-recovery.tex)

We construct a coherent boundary-restriction instrument for the nonnormal Young subgroup H=⟨(12)⟩ of S3. Both endpoint codes use thirteen six-level edge systems and have quantum distance exactly three. A parallel heralded fast path implements the intended coset Kraus maps with input-independent ideal success probability 1/9. Accepted branches containing one arbitrary preverification one-edge fault preserve the retained qubit, assuming trusted terminal checks and reliable classical control.

The construction uses Ian Xiao's [Bimodule String Diagrams and the Generalized Mackey Decomposition](https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean): eligible dots and trace caps evaluate the logical maps; ordered-block parabolic intersections give two Mackey sectors, which are explicitly refined into three coset outcomes. The paper proves the connection to the physical lattice, including normalization, and supplies worked examples.

This is a finite heralded prototype. It does not establish noisy terminal-check protection, a threshold, or deterministic recovery of rejected unknown inputs. General ideal sequential surgery is prior work. [Source status and corrections](source/status-and-corrections.md) distinguish established literature, this construction, and outstanding questions.

## Reproduce

With Python 3, run:

```sh
python3 research/diagram-bridge/check_formulas.py
python3 research/construction/explore_ladder.py
python3 research/fault-testing/microscopic_audit.py
```

The last script checks 279936 input configurations, all 92 supports of size at most two, 54 nonzero sequential branch columns, the parallel acceptance count, and specified fault counterexamples using exact integer arithmetic. General Kraus-fault statements have algebraic proofs in the paper.

Build the PDF using `bash tools/build-paper.sh` with TeX Live, AMS packages, Latin Modern and TikZ installed.

Lean formalization follows the completed English paper. Formal proof completion has not yet been claimed. The pinned toolchain is Lean 4.36.0-rc2 with mathlib048fffa. Exact supplier provenance, compatible owner-library import checks, and subsequent native verification evidence are retained in this repository.

## AI usage disclaimer

All proof ideas are generated with the assistance of Codex and GPT-6.1 Sol, using theories developed in [Bimodule String Diagrams and the Generalized Mackey Decomposition](https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean).
