import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric

open scoped Classical

abbrev WalkVector (n : ℕ) := Fin n → ℂ
abbrev WalkController (n : ℕ) := List Bool → ℝ × Option (Fin n)

noncomputable def treeStep {n : ℕ} (G : SimpleGraph (Fin n))
    (t : ℝ) (ψ : WalkVector n) : WalkVector n :=
  (NormedSpace.exp (((-Complex.I) * (t : ℂ)) • G.adjMatrix ℂ)).mulVec ψ

noncomputable def branchWeight {n : ℕ} (ψ : WalkVector n) : ℝ :=
  ∑ i, Complex.normSq (ψ i)

noncomputable def flatWeight {n : ℕ} (ψ : WalkVector n) : ℝ :=
  if ∀ i, (n : ℝ) * Complex.normSq (ψ i) = branchWeight ψ
  then branchWeight ψ else 0

noncomputable def successBy {n : ℕ} (G : SimpleGraph (Fin n)) (P : WalkController n) :
    ℕ → List Bool → WalkVector n → ℝ
  | 0, _, _ => 0
  | k + 1, h, ψ =>
    let φ := treeStep G (P h).1 ψ
    match (P h).2 with
    | none => flatWeight φ
    | some a =>
      successBy G P k (false :: h) (fun i => if i = a then 0 else φ i) +
      successBy G P k (true :: h) (fun i => if i = a then φ i else 0)

def wishpool_target_prop : Prop :=
  ∀ d : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsTree ∧
    (∃ x y, d ≤ G.dist x y) ∧
    ∃ P : WalkController n, ∀ a : Fin n,
      Filter.Tendsto (fun k => successBy G P k [] (fun i => if i = a then 1 else 0))
        Filter.atTop (nhds 1)

