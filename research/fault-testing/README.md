# Independent exact fault audit

The main result is the self-contained [fault-model-and-certificate.tex](fault-model-and-certificate.tex), also compiled as [PDF](fault-model-and-certificate.pdf). It certifies a thirteen-edge parallel heralded S3-to-H conversion **under trusted terminal local checks and the specified classical-control model**. Its branch is `(1/3)V_mix K_r`, ideal acceptance is `1/9`, and both endpoint codes have distance three. Arbitrary one-edge preverification faults, including arbitrary faulty coarse-measurement instruments, either reject or act as a scalar on the retained qubit in every accepted branch. Unknown inputs are not claimed to be retryable after abort.

This is not a noisy terminal-check circuit certificate. A single unrestricted shared controller fault acting on all three final correction gates can be an undetected logical X; the draft proves and tests that counterexample.

Run these exact standard-library scripts from the repository root:

```sh
python3 research/fault-testing/microscopic_audit.py
python3 research/fault-testing/exact_audit.py
```

The first writes [microscopic-results.json](microscopic-results.json): exhaustive ideal branch/configuration checks, endpoint support criteria, valid-trit faults and controller counterexample. General Kraus and all-location fault assertions are proved algebraically in the TeX draft; they are not mislabeled as exhaustive noisy-circuit simulations.

The second writes [results.json](results.json), supporting the earlier isolated-row analysis [REPORT.md](REPORT.md). That report preserves the distance-one row counterexample, the fixed-gauge one-round obstruction, and full-prefix compression failure. Its row no-go does not extend to the larger two-dimensional code.

No confirmed source error was found in the original Appendices E/F. Own failed constructions and overstrong marginal-factorization assumptions are recorded as model/argument issues, not literature errors.
