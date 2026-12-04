# Local helper for the three-edge sign operator

`Support.lean` reproduces the reviewed endpoint's exact basis-kernel support
predicate. `diagonal_coeff_eq` proves that diagonal coefficients agree for
configurations with the same labels on the support. `toggle_forces_mem`
therefore forces an edge into every support if changing only that edge
changes a diagonal coefficient. Both compile with standard axioms under
real project imports; the log and source-bound receipt are included.

For the actual sign operator, use the all-identity configuration and replace
one chosen top-edge label by a transposition. Its diagonal coefficient
changes from +1 to -1. Apply `toggle_forces_mem` separately to the three
edges, obtain `top ⊆ S`, and use `Finset.card_le_card`. This does not depend
on a code-distance lower bound, so it avoids a circular route through the
distance theorem that uses this operator as its upper-bound witness.

The concrete sign action, the three-edge support witness and its cardinality,
the action on the actual encoded vectors, and nonscalarity remain existing
native endpoint obligations. These generic lemmas alone do not close that
endpoint or add a new planned prerequisite. Native authors may include the
local declarations below the import in their support; no external compiled
module or upstream rebuild is required.
