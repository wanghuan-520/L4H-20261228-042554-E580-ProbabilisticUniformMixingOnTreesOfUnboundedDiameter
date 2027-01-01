# Finite trials and local correction for E580

The opening argument on prime paths uses projection limits, a finite correction
of the projection times, and retries after unsuccessful measurements. This
package formalizes reusable steps in the correction and retry parts using the
frozen `Target.lean`. [Written prime-path proof](https://github.com/lean4human/L4H-20261228-042554-E580-ProbabilisticUniformMixingOnTreesOfUnboundedDiameter/issues/2) · [Original question, §6(a)](https://arxiv.org/pdf/2605.04414v3#page=22)

- `WalkWeights.lean` proves preservation of branch weight under the matrix
  exponential, additivity under the binary projection, and bounds and
  monotonicity for `successBy`.
- `RoundCompiler.lean` compiles finite trials with retries into the frozen
  controller on newest-first Boolean histories. A trial of depth `D` conserving
  mass at every input and succeeding on a fraction at least `η` of that mass
  yields success weight at least `1 - (1 - η)^r` times the initial weight by depth
  `r * D`. The success weight tends to the initial weight when `0 < η ≤ 1`.
- `BasisReset.lean` reduces the trial conditions to coordinate-supported inputs
  by prefixing a zero-time basis measurement implemented by binary tests.
  `TrialScaling.lean` reduces verification further to one normalized input per
  basis coordinate. It chooses a common positive fraction by a finite minimum.
  The resulting single controller works on any input vector.
- `CorrectionJacobian.lean` checks the derivative of one moving orthogonal
  projection, the formula for a time column given the slice and full derivative,
  and the triangular crossing-product matrix and its continuous linear inverse.
  `CorrectionLocalSection.lean` uses a bijective time block of the strict
  derivative to choose correction times for a sufficiently late term of any
  convergent approximation sequence, preserving a nonzero continuous output.
  `CorrectionWord.lean` verifies the single-time slice of a finite rank-one
  projection word and its joint strict differentiability when the normal curve
  is continuously differentiable.

To obtain the full frozen theorem, the path construction still needs to supply
positive gains and conservation for the actual finite trial branches, and identify
the path projection product with the hypotheses of the strict derivative
and local correction lemmas. This package leaves the path crossing basis,
frequency-to-orbit density, and nonzero transfer into the chosen endpoint
as open formalization tasks. The odd-path and positive-wait extensions are
related written results. The frozen statement allows zero-time measurements.
[Prior spectral verification](https://github.com/lean4human/L4H-20261228-042554-E580-ProbabilisticUniformMixingOnTreesOfUnboundedDiameter/issues/2#issuecomment-8143739466) · [Positive waits and single endpoint](https://github.com/lean4human/L4H-20261228-042554-E580-ProbabilisticUniformMixingOnTreesOfUnboundedDiameter/issues/2#issuecomment-8232546489)

Run `bash replay.sh /absolute/path/to/lake/environment` from this directory
with Lean 4.35.0 and `leanchecker` on PATH. The environment must have a built
Mathlib at the pinned commit checked by the script. Replay compiles the eight
modules in a fresh temporary directory with trust zero and warnings as errors,
and then checks their compiled declarations.

Codex (GPT-6) formalized the mass and controller lemmas, including the basis
reset and scaling. A parallel Codex worker formalized and kernel-checked the
correction and local section lemmas. A separate Codex worker traced the paper
and the posted extensions. The original exposition is CC BY 4.0. The Lean
source follows the topic repository's Apache-2.0 license.
