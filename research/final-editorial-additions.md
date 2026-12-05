# Final editorial pass after native proof completion

The mathematical English source remains frozen during proof work. These are proposed editorial changes for the final checked publication, with no new theorem or changed hypothesis.

1. Add the plain tick and **Lean verified** only after every article endpoint and necessary prerequisite has compiled with the allowed axioms and the continuing coordinator has verified the actual proof graph against current hashes.
   As a final minimal connection check, import the registered compiled modules in a fresh file without local support parameters and check each constant, with explicit `@`, at its exact reviewed type. This rules out accidentally captured development parameters. Use existing artifacts and the shared compiler slot; do not rebuild upstream.
2. Cite the standard Knill–Laflamme recovery criterion at its use in `english/physical-construction.tex`, and add the original published reference to the bibliography. Preserve the theorem statements and proof argument.
3. Update `README-introduction.md` and the final README so their current “remaining proofs” wording reflects the actual final status, without public internal workflow-stage labels.
4. Rebuild and inspect the PDF. Bind the final editorial source/PDF hashes separately from the authentic earlier frozen versions. Record that the verified mathematical statements are unchanged.

## Verified classic citation

Emanuel Knill and Raymond Laflamme, “Theory of quantum error-correcting codes,” *Physical Review A* **55**, 900 (1997), published 1 February 1997, DOI [10.1103/PhysRevA.55.900](https://doi.org/10.1103/PhysRevA.55.900).

The publisher’s landing page was read directly on 2026-12-03. The accessible preprint is [*A Theory of Quantum Error-Correcting Codes*, quant-ph/9604034v1](https://arxiv.org/abs/quant-ph/9604034v1), submitted 26 April 1996. Its Theorem 3.2, equations (19)–(20), gives the scalar-compression criterion; Theorems 3.3 and 3.5 connect it with recovery and a syndrome factorization. These portions of the preprint were read directly. Use the publisher’s verified journal metadata for the final entry.

Suggested bibliography text:

```tex
\bibitem{KnillLaflamme} Emanuel Knill and Raymond Laflamme,
\emph{Theory of quantum error-correcting codes},
Physical Review A \textbf{55}, 900 (1997),
\url{https://doi.org/10.1103/PhysRevA.55.900}.
```

This is a citation and provenance improvement. It is not a newly claimed research result, an imported Lean proof, or a defect attributed to the mathematical literature. The actual finite syndrome-recovery Lean theorem remains a native proof obligation until registered.

## Verified physical-model citation

At the opening of `english/quantum-foundations.tex`, cite Preskill's standard
model, retaining the existing postulates verbatim. Precise reading limits and
an unrelated, unused repeatability side-claim correction are in
`source/quantum-foundation-reference-check.md`. This is an additional citation
only. Append the entry after the existing entries so the owner and Physlib
reference numbers remain stable.

```tex
\bibitem{PreskillFoundations} John Preskill,
\emph{Lecture Notes for Ph219/CS219: Quantum Information},
Chapter 2, Sections 2.1 and 2.3.1 (July 2015),
\url{https://www.preskill.caltech.edu/ph219/chap2_15.pdf};
Chapter 3, Sections 3.1.2, 3.2.4 and 3.2.6 (October 2018),
\url{https://www.preskill.caltech.edu/ph219/chap3_15.pdf}.
```

## Source-status precision in the final paper

The current main TeX still says “No confirmed error in consulted literature was
established.” The later reference check now records the unused Preskill
repeatability side-claim counterexample. In the final editorial pass, narrow
that sentence to “No confirmed error was found in the research articles used
for the construction.” The already updated source/status-and-corrections.md and
quantum-foundation-reference-check.md retain the separate foundation finding.
This corrects an editorial status sentence only; no mathematical statement,
assumption or proof changes. Include the foundation finding and the repaired
generated-only missing-U Lean translation in the final integrity report.
