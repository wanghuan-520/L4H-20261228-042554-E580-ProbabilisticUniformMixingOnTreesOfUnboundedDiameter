import RoundCompiler

open Filter
open scoped Topology

namespace E580.Round

variable {n : ℕ}

/-- Test the listed coordinates in order, running the corresponding branch on the
first positive outcome. If every test is negative, restart. -/
def basisReset (p : Fin n → Round n) : List (Fin n) → Round n
  | [] => .retry
  | a :: as => .test 0 a (basisReset p as) (p a)

theorem treeStep_zero (G : SimpleGraph (Fin n)) (ψ : WalkVector n) :
    treeStep G 0 ψ = ψ := by
  simp [treeStep]

theorem evaluate_basisReset_conserve (G : SimpleGraph (Fin n)) (p : Fin n → Round n)
    (h : ∀ a ψ, evaluate G 1 (p a) (acceptAt ψ a) = branchWeight (acceptAt ψ a))
    (as : List (Fin n)) (ψ : WalkVector n) :
    evaluate G 1 (basisReset p as) ψ = branchWeight ψ := by
  induction as generalizing ψ with
  | nil => simp [basisReset, evaluate]
  | cons a as ih =>
    simp only [basisReset, evaluate, treeStep_zero, ih, h]
    exact measurement_weight ψ a

theorem evaluate_basisReset_gain (G : SimpleGraph (Fin n)) (p : Fin n → Round n)
    (η : ℝ)
    (h : ∀ a ψ, η * branchWeight (acceptAt ψ a) ≤ evaluate G 0 (p a) (acceptAt ψ a))
    (as : List (Fin n)) (ψ : WalkVector n)
    (covered : ∀ a, a ∉ as → ψ a = 0) :
    η * branchWeight ψ ≤ evaluate G 0 (basisReset p as) ψ := by
  induction as generalizing ψ with
  | nil =>
    have hz : ψ = 0 := funext fun a => covered a (by simp)
    subst ψ
    simp [basisReset, evaluate, branchWeight]
  | cons a as ih =>
    have rest : ∀ b, b ∉ as → rejectAt ψ a b = 0 := by
      intro b hb
      by_cases e : b = a
      · simp [rejectAt, e]
      · simp [rejectAt, e, covered b (by simpa [e] using hb)]
    simp only [basisReset, evaluate, treeStep_zero]
    calc
      η * branchWeight ψ =
          η * branchWeight (rejectAt ψ a) + η * branchWeight (acceptAt ψ a) := by
        rw [← mul_add]
        congr 1
        exact (measurement_weight ψ a).symm
      _ ≤ _ := add_le_add (ih _ rest) (h a ψ)

theorem basisReset_attempt_limit (G : SimpleGraph (Fin n)) (p : Fin n → Round n)
    (η : ℝ) (hp : 0 < η) (hp' : η ≤ 1)
    (conserve : ∀ a ψ, evaluate G 1 (p a) (acceptAt ψ a) = branchWeight (acceptAt ψ a))
    (gain : ∀ a ψ, η * branchWeight (acceptAt ψ a) ≤ evaluate G 0 (p a) (acceptAt ψ a))
    (ψ : WalkVector n) :
    Tendsto (fun k => successBy G (controller (basisReset p (List.finRange n))) k [] ψ)
      atTop (𝓝 (branchWeight ψ)) := by
  apply repeated_attempt_limit G _ η hp hp'
  · exact evaluate_basisReset_conserve G p conserve _
  · intro φ
    exact evaluate_basisReset_gain G p η gain _ φ (by simp)

#print axioms basisReset_attempt_limit

end E580.Round
