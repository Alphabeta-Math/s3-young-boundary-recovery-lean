# Expected cost for fresh input preparations

`Retry.lean` compiled with exit code zero; all six printed declarations use only propext, Classical.choice and Quot.sound. The receipt binds the exact source and compiler log. Earlier failed files/logs are unsuccessful development evidence.

For independent measurable Boolean trials with a common success probability p, the expectation of the number of attempts is p inverse, including the infinite value at p=0. The proof first uses finite independence to compute k-failure prefixes, then interchanges the nonnegative sum and integral and applies mathlib's ENNReal geometric-series theorem. The two checked specializations give 9 at p=1/9 and 54/5 at p=5/54.

Example: with success probability 1/9, P(first k trials fail)=(8/9)^k, so summing these tails gives 9 fresh preparations. The physical success probabilities, supply of replacement inputs, and independence must be established separately. This does not authorize reusing an unknown quantum state after an abort and grants no native article-endpoint credit.

Actual mathlib use at pinned revision 048fffa1dbcd080d3058fab41d8c188168595c22 (Apache-2.0): `iIndepFun.measure_inter_preimage_eq_mul` in Probability/Independence/Basic.lean, `lintegral_tsum` in MeasureTheory/Integral/Lebesgue/Add.lean, and `ENNReal.tsum_geometric` in Analysis/SpecificLimits/Basic.lean. The exact local source statements were inspected and applied.
