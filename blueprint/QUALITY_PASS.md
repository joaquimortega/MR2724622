# Quality pass (Tau Ceti filters)

Final pass (23 December 2026) on the finished formalization (tag `proved`), with the guide `GUIDE_quality.md`: four agents on disjoint groups of modules, and a last pass over the whole project.

Mechanical checks on the final tree:

* No `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `nolint` or `maxHeartbeats` in `HormanderTraces/`.
* The 23 theorems of `comparator/challenge.json` depend only on `propext`, `Classical.choice` and `Quot.sound`.
* The library builds without warnings with the Mathlib standard linter set.
* `#lint in HormanderTraces` (14 linters): 0 errors in 232 declarations, plus 129 automatically generated ones.
* No line is longer than 100 characters.
* `scripts/check_binders.py HormanderTraces`: 0 numerals or variables of doubtful type. `NatBinders` on the 23 theorems: the only variables in `ℕ` are orders of differences, numbers of sequences and indices.
* `scripts/check_statements.py scaffold-reviewed .`: no statement of the reviewed scaffold has changed.
* `lake comparator` accepts the 23 theorems (`comparator/last_run.log`).

What changed:

- **Q1, library duplicates.** Replaced by library lemmas: the choice of a maximal family of disjoint discs (Vitali, Mathlib), the estimate of the difference quotient near the node (Schwarz's lemma, Mathlib), the area of a disc and the bound of the pseudo-hyperbolic
  distance (Tau Ceti), the convergence of the coordinates in `ℓ^∞` (Mathlib), some manipulations of products over `Fin`. `exact?` was tried on about 25 statements, with two timeouts; it does not search the Tau Ceti modules that the project does not import (these were searched by name), so
  other duplicates cannot be excluded. `‖z - a‖ ≤ 2ρ(z, a)` is in `Conformal/Poincare/Topology.lean` of Tau Ceti, which is not compiled in the shared store: our short proof stays.
- **Q2, project duplicates.** One lemma each for: the comparison of radii `a e^{-B p}` and (wd1) in exponential form (`Weight`), the facts on the points of the discs of the covering (`IsSeparatedCover.near`, `mem_ball_self`, `eq_of_mem_ball` in `Covering`), the interpolation of one value
  (`IsInterpolating.exists_apply_eq`).
- **Q3, hypotheses and imports.** Unused hypotheses of private lemmas were dropped; unused `open`s and imports were removed. Whether each hypothesis of the public lemmas can be weakened was not tested systematically.
- **Q4, proofs.** Long proofs (up to 168 lines) were divided into lemmas that state a step of the blueprint. The longest declaration is now `cover_step`, with 84 lines, 10 of them the statement.
- **Q5, names and docstrings.** Every public declaration has a docstring; the module docstrings say what is proved, how, and where it is in the paper. The Korenblum weight and the sparse sequences are in their own file.
- **Q6, blueprint.** Section "Implementation notes" in the documents, with the differences between the final proofs and the plan.
