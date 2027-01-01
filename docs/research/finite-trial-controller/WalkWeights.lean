import Target
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic

open Matrix
open scoped Matrix Classical

namespace E580

private noncomputable def generator {n : ℕ} (G : SimpleGraph (Fin n)) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℂ := ((-Complex.I) * (t : ℂ)) • G.adjMatrix ℂ

private theorem generator_adjoint {n : ℕ} (G : SimpleGraph (Fin n)) (t : ℝ) :
    (generator G t)ᴴ = -generator G t := by
  ext i j
  by_cases h : G.Adj i j
  · simp [generator, Matrix.conjTranspose_apply, SimpleGraph.adjMatrix_apply, h, G.adj_symm h]
  · have h' : ¬ G.Adj j i := fun hij => h (G.adj_symm hij)
    simp [generator, Matrix.conjTranspose_apply, SimpleGraph.adjMatrix_apply, h, h']

private theorem walk_unitary {n : ℕ} (G : SimpleGraph (Fin n)) (t : ℝ) :
    (NormedSpace.exp (generator G t))ᴴ * NormedSpace.exp (generator G t) = 1 := by
  rw [← Matrix.exp_conjTranspose, generator_adjoint,
    ← Matrix.exp_add_of_commute (-generator G t) (generator G t) (Commute.refl (generator G t)).neg_left]
  simp

private theorem dot_weight {n : ℕ} (ψ : WalkVector n) :
    star ψ ⬝ᵥ ψ = (branchWeight ψ : ℂ) := by
  simp only [dotProduct, branchWeight, Complex.ofReal_sum, Pi.star_apply]
  exact Finset.sum_congr rfl fun _ _ => Complex.normSq_eq_conj_mul_self.symm

theorem treeStep_weight {n : ℕ} (G : SimpleGraph (Fin n)) (t : ℝ) (ψ : WalkVector n) :
    branchWeight (treeStep G t ψ) = branchWeight ψ := by
  apply Complex.ofReal_injective
  rw [← dot_weight, ← dot_weight]
  change star ((NormedSpace.exp (generator G t)).mulVec ψ) ⬝ᵥ
    ((NormedSpace.exp (generator G t)).mulVec ψ) = star ψ ⬝ᵥ ψ
  rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, walk_unitary, vecMul_one]

private theorem weight_nonnegative {n : ℕ} (ψ : WalkVector n) : 0 ≤ branchWeight ψ :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem measurement_weight {n : ℕ} (ψ : WalkVector n) (a : Fin n) :
    branchWeight (fun i => if i = a then 0 else ψ i) +
      branchWeight (fun i => if i = a then ψ i else 0) = branchWeight ψ := by
  unfold branchWeight
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by by_cases h : i = a <;> simp [h]

private theorem flatWeight_bounds {n : ℕ} (ψ : WalkVector n) :
    0 ≤ flatWeight ψ ∧ flatWeight ψ ≤ branchWeight ψ := by
  unfold flatWeight
  split <;> simp [weight_nonnegative]

theorem success_bounds {n : ℕ} (G : SimpleGraph (Fin n)) (P : WalkController n)
    (k : ℕ) (h : List Bool) (ψ : WalkVector n) :
    0 ≤ successBy G P k h ψ ∧ successBy G P k h ψ ≤ branchWeight ψ := by
  induction k generalizing h ψ with
  | zero => exact ⟨le_rfl, weight_nonnegative ψ⟩
  | succ k ih =>
    let φ := treeStep G (P h).1 ψ
    cases hp : (P h).2 with
    | none =>
      have hb := flatWeight_bounds φ
      simpa only [successBy, hp, ← treeStep_weight G (P h).1 ψ] using hb
    | some a =>
      have h0 := ih (false :: h) (fun i => if i = a then 0 else φ i)
      have h1 := ih (true :: h) (fun i => if i = a then φ i else 0)
      simp only [successBy, hp]
      refine ⟨add_nonneg h0.1 h1.1, ?_⟩
      exact (add_le_add h0.2 h1.2).trans (by rw [measurement_weight, treeStep_weight])

theorem success_monotone {n : ℕ} (G : SimpleGraph (Fin n)) (P : WalkController n)
    (h : List Bool) (ψ : WalkVector n) :
    Monotone (fun k => successBy G P k h ψ) := by
  apply monotone_nat_of_le_succ
  intro k
  induction k generalizing h ψ with
  | zero =>
    exact (success_bounds G P 1 h ψ).1
  | succ k ih =>
    cases hp : (P h).2 with
    | none => simp [successBy, hp]
    | some a =>
      simp only [successBy, hp]
      exact add_le_add (ih (false :: h) _) (ih (true :: h) _)

#print axioms treeStep_weight
#print axioms success_bounds
#print axioms success_monotone

end E580
