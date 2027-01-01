import BasisReset

open Filter
open scoped Topology Classical

namespace E580.Round

variable {n : ℕ}

private theorem treeStep_smul (G : SimpleGraph (Fin n)) (t : ℝ) (z : ℂ)
    (ψ : WalkVector n) : treeStep G t (z • ψ) = z • treeStep G t ψ := by
  exact Matrix.mulVec_smul _ _ _

private theorem branchWeight_smul (z : ℂ) (ψ : WalkVector n) :
    branchWeight (z • ψ) = Complex.normSq z * branchWeight ψ := by
  simp only [branchWeight, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]

private theorem flatWeight_smul (z : ℂ) (ψ : WalkVector n) :
    flatWeight (z • ψ) = Complex.normSq z * flatWeight ψ := by
  by_cases hz : z = 0
  · simp [hz, flatWeight, branchWeight]
  have hsq : Complex.normSq z ≠ 0 := by simpa using hz
  have h (i : Fin n) :
      (n : ℝ) * Complex.normSq ((z • ψ) i) = branchWeight (z • ψ) ↔
        (n : ℝ) * Complex.normSq (ψ i) = branchWeight ψ := by
    rw [branchWeight_smul, Pi.smul_apply, smul_eq_mul, map_mul, mul_left_comm,
      mul_right_inj' hsq]
  unfold flatWeight
  have he := forall_congr' h
  by_cases hflat : ∀ i, (n : ℝ) * Complex.normSq (ψ i) = branchWeight ψ
  · rw [ite_eq_left hflat, ite_eq_left (he.mpr hflat), branchWeight_smul]
  · rw [ite_eq_right hflat, ite_eq_right (fun hh => hflat (he.mp hh)), mul_zero]

theorem evaluate_smul (G : SimpleGraph (Fin n)) (c : ℝ) (p : Round n)
    (z : ℂ) (ψ : WalkVector n) :
    evaluate G c p (z • ψ) = Complex.normSq z * evaluate G c p ψ := by
  induction p generalizing ψ with
  | retry => simp [evaluate, branchWeight_smul, mul_left_comm]
  | stop t => simp [evaluate, treeStep_smul, flatWeight_smul]
  | test t a no yes ihNo ihYes =>
    have hn (φ : WalkVector n) : rejectAt (z • φ) a = z • rejectAt φ a := by
      ext i
      by_cases h : i = a <;> simp [rejectAt, h]
    have hy (φ : WalkVector n) : acceptAt (z • φ) a = z • acceptAt φ a := by
      ext i
      by_cases h : i = a <;> simp [acceptAt, h]
    simp [evaluate, treeStep_smul, hn, hy, ihNo, ihYes, mul_add]

def basisInput (a : Fin n) : WalkVector n :=
  fun i => if i = a then 1 else 0

theorem basisInput_weight (a : Fin n) : branchWeight (basisInput a) = 1 := by
  simp [branchWeight, basisInput, apply_ite Complex.normSq]

/-- Verification on the normalized basis inputs suffices for an exact repeated
controller. A common positive gain is obtained by taking a finite minimum. -/
theorem controller_of_basis_trials (G : SimpleGraph (Fin n)) (p : Fin n → Round n)
    (conserve : ∀ a, evaluate G 1 (p a) (basisInput a) = 1)
    (gain : ∀ a, 0 < evaluate G 0 (p a) (basisInput a)) :
    ∃ P : WalkController n, ∀ ψ : WalkVector n,
      Tendsto (fun k => successBy G P k [] ψ) atTop (𝓝 (branchWeight ψ)) := by
  let q := fun a => evaluate G 0 (p a) (basisInput a)
  let s : Finset ℝ := insert 1 (Finset.univ.image q)
  have hs : s.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let η := s.min' hs
  have hpos : 0 < η := by
    have hmem := Finset.min'_mem s hs
    change η ∈ insert 1 (Finset.univ.image q) at hmem
    rcases Finset.mem_insert.mp hmem with h | h
    · rw [h]
      norm_num
    · obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h
      rw [← ha]
      exact gain a
  have hone : η ≤ 1 := Finset.min'_le s _ (Finset.mem_insert_self _ _)
  have hq (a : Fin n) : η ≤ q a :=
    Finset.min'_le s _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem q (Finset.mem_univ a)))
  have hinput (ψ : WalkVector n) (a : Fin n) : acceptAt ψ a = ψ a • basisInput a := by
    ext i
    by_cases hi : i = a <;> simp [acceptAt, basisInput, hi]
  refine ⟨controller (basisReset p (List.finRange n)), fun ψ => ?_⟩
  apply basisReset_attempt_limit G p η hpos hone _ _ ψ
  · intro a φ
    rw [hinput, evaluate_smul, branchWeight_smul, basisInput_weight, conserve]
  · intro a φ
    rw [hinput, evaluate_smul, branchWeight_smul, basisInput_weight, mul_one, mul_comm η]
    exact mul_le_mul_of_nonneg_left (hq a) (Complex.normSq_nonneg _)

#print axioms controller_of_basis_trials

end E580.Round
