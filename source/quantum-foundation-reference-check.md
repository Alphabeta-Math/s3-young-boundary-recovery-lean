# Reference check for the adopted quantum-mechanical model

John Preskill's Caltech *Quantum Information* notes were read through the
connected web tool's extraction of the primary PDFs on 3 December 2026:

- [Chapter 2](https://www.preskill.caltech.edu/ph219/chap2_15.pdf), updated
  July 2015: §2.1, pp. 3–7, states, measurement probabilities, unitary dynamics
  and tensor-product composition; §2.3.1, pp. 16–20, density operators and
  partial trace, especially equations (2.63), (2.66) and (2.67).
- [Chapter 3](https://www.preskill.caltech.edu/ph219/chap3_15.pdf), actually
  updated **October 2018** despite its filename: §3.1.2, pp. 8–10, equations
  (3.23)–(3.29), generalized measurements; §3.2.4, pp. 16–17, equations
  (3.51)–(3.56), instruments and probabilities; §3.2.6, pp. 18–19, the
  identity-reference interpretation of complete positivity.

Reading was limited to these passages and adjacent context, not the entire
two chapters. Local direct downloads failed (HTTP 403 and a certificate
error); no local primary-PDF hash or visual inspection is claimed.
The web screenshot calls returned textual placeholders, not inspectable
images. The successful reading evidence is the primary-PDF text extraction.
These sources support the standard physical model; they are not imported
Lean proofs or a proof of empirical postulates.

## One unrelated repeatability claim fails for general Kraus operators

Chapter 3, §3.1.2, p. 10, immediately after (3.28), claims that repeatability
for arbitrary initial states requires `M_b M_a = δ_ba M_a` up to phase.
This necessity fails without an additional restriction on the Kraus maps.
The preceding general unitary-ancilla formulation does not impose positivity
of the individual Kraus maps.

On a three-dimensional complex Hilbert space let

```
M0 = [0 1 0; 1 0 0; 0 0 0],
M1 = [0 0 0; 0 0 0; 0 0 1].
```

Their adjoint-square sum is identity. For every a,b in {0,1},
`(M_b M_a)†(M_b M_a) = δ_ba M_a†M_a`. Consequently every possible first
outcome is repeated with conditional probability one, for every input
state. This includes mixed states by taking traces. Yet `M0²` has (0,0)
entry one, whereas every scalar multiple of `M0` has that entry zero.
Thus even an arbitrary complex scalar, and in particular any phase, cannot
give the claimed equality. The recorded outcome is repeatable while a
unitary swap occurs within its two-dimensional outcome space.

`research/check-repeatability-counterexample.py` checks all these matrix
identities with exact integer arithmetic. Its output is retained in
`evidence/repeatability-counterexample.json`. This is a confirmed logical
counterexample to the quoted extracted sentence under its stated general
Kraus hypotheses. A corrected necessary and sufficient condition is the
Gram identity displayed above; equality of the Kraus products up to phase
is stronger and sufficient. The paper does not use the erroneous necessity:
it proves its actual projectors, circuits and completeness directly.

## Extracted typographic concerns, not confirmed mathematical findings

Chapter 2's extracted text has a repeated ket in (2.10), p. 6, and a
duplicated phi in the nearby superposition sentence on p. 4. Without an
inspectable PDF rendering these remain possible extraction or typographic
artifacts. They are not used as equations, not attributed as confirmed
mathematical errors, and have no effect on this project's assumptions.
