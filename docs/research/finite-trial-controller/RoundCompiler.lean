import WalkWeights
import Mathlib.Topology.Order.MonotoneConvergence

open Filter
open scoped Topology

namespace E580

/-- A finite decision tree for one attempt. A restart consumes no observation. -/
inductive Round (n : ℕ)
  | retry
  | stop (time : ℝ)
  | test (time : ℝ) (vertex : Fin n) (no yes : Round n)

namespace Round

variable {n : ℕ}

def view (base : Round n) : Round n → Round n
  | retry => base
  | stop t => stop t
  | test t a no yes => test t a no yes

@[simp] theorem view_base (base : Round n) : view base base = base := by cases base <;> rfl

def advance (base current : Round n) (result : Bool) : Round n :=
  match view base current with
  | test _ _ no yes => if result then yes else no
  | other => other

def decode (base : Round n) (h : List Bool) : Round n :=
  h.reverse.foldl (advance base) base

theorem decode_cons (base : Round n) (b : Bool) (h : List Bool) :
    decode base (b :: h) = advance base (decode base h) b := by
  simp [decode, List.reverse_cons, List.foldl_append]

def action : Round n → ℝ × Option (Fin n)
  | retry => (0, none)
  | stop t => (t, none)
  | test t a _ _ => (t, some a)

def controller (base : Round n) : WalkController n :=
  fun h => action (view base (decode base h))

def depth : Round n → ℕ
  | retry => 0
  | stop _ => 1
  | test _ _ no yes => max no.depth yes.depth + 1

def rejectAt (φ : WalkVector n) (a : Fin n) : WalkVector n :=
  fun i => if i = a then 0 else φ i

def acceptAt (φ : WalkVector n) (a : Fin n) : WalkVector n :=
  fun i => if i = a then φ i else 0

noncomputable def evaluate (G : SimpleGraph (Fin n)) (c : ℝ) : Round n → WalkVector n → ℝ
  | retry, ψ => c * branchWeight ψ
  | stop t, ψ => flatWeight (treeStep G t ψ)
  | test t a no yes, ψ =>
      let φ := treeStep G t ψ
      evaluate G c no (rejectAt φ a) + evaluate G c yes (acceptAt φ a)

theorem evaluate_affine (G : SimpleGraph (Fin n)) (p : Round n) (c : ℝ)
    (ψ : WalkVector n) :
    evaluate G c p ψ = (1-c) * evaluate G 0 p ψ + c * evaluate G 1 p ψ := by
  induction p generalizing ψ with
  | retry => simp [evaluate]
  | stop t => simp only [evaluate]; ring
  | test t a no yes ihNo ihYes =>
    simp only [evaluate]
    rw [ihNo, ihYes]
    ring

theorem evaluation_lower (G : SimpleGraph (Fin n)) (base p : Round n)
    (c : ℝ) (k : ℕ)
    (restart : ∀ h ψ, view base (decode base h) = base →
      c * branchWeight ψ ≤ successBy G (controller base) k h ψ)
    (h : List Bool) (ψ : WalkVector n)
    (hc : view base (decode base h) = view base p) :
    evaluate G c p ψ ≤ successBy G (controller base) (k + depth p) h ψ := by
  induction p generalizing h ψ with
  | retry =>
    simpa [evaluate, depth] using restart h ψ hc
  | stop t =>
    have hp : controller base h = (t, none) := by
      rw [controller, hc]
      rfl
    simp [evaluate, depth, successBy, hp]
  | test t a no yes ihNo ihYes =>
    have hp : controller base h = (t, some a) := by
      rw [controller, hc]
      rfl
    have hd0 : decode base (false :: h) = no := by
      rw [decode_cons]
      rw [advance, hc]
      rfl
    have hd1 : decode base (true :: h) = yes := by
      rw [decode_cons]
      rw [advance, hc]
      rfl
    let φ := treeStep G t ψ
    have h0 := ihNo (false :: h) (rejectAt φ a) (by rw [hd0])
    have h1 := ihYes (true :: h) (acceptAt φ a) (by rw [hd1])
    have e0 := (success_monotone G (controller base) (false :: h) (rejectAt φ a))
      (Nat.add_le_add_left (le_max_left (depth no) (depth yes)) k)
    have e1 := (success_monotone G (controller base) (true :: h) (acceptAt φ a))
      (Nat.add_le_add_left (le_max_right (depth no) (depth yes)) k)
    rw [show k + depth (test t a no yes) = k + max (depth no) (depth yes) + 1 by
      simp [depth, Nat.add_assoc]]
    simp only [successBy, hp, evaluate]
    exact add_le_add (h0.trans e0) (h1.trans e1)

/-- Compiles repeated finite trials into the exact history-indexed controller.
Each completed trial must account for its mass, and its flat output must
have at least a fixed fraction of the input mass. -/
theorem repeated_attempt (G : SimpleGraph (Fin n)) (base : Round n) (η : ℝ)
    (hp' : η ≤ 1)
    (conserve : ∀ ψ, evaluate G 1 base ψ = branchWeight ψ)
    (gain : ∀ ψ, η * branchWeight ψ ≤ evaluate G 0 base ψ)
    (r : ℕ) (h : List Bool) (ψ : WalkVector n)
    (hc : view base (decode base h) = base) :
    (1-(1-η)^r) * branchWeight ψ ≤
      successBy G (controller base) (r * depth base) h ψ := by
  induction r generalizing h ψ with
  | zero => simp [successBy]
  | succ r ih =>
    let c := 1-(1-η)^r
    have hc' : 0 ≤ 1-c := by dsimp [c]; linarith [pow_nonneg (sub_nonneg.mpr hp') r]
    have bound := evaluation_lower G base base c (r * depth base)
      (fun h ψ hm => ih h ψ hm) h ψ (by simpa using hc)
    rw [Nat.succ_mul]
    apply le_trans _ bound
    rw [evaluate_affine, conserve]
    calc
      (1 - (1 - η) ^ (r+1)) * branchWeight ψ =
          (1-c) * (η * branchWeight ψ) + c * branchWeight ψ := by
            dsimp [c]
            rw [pow_succ]
            ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (gain ψ) hc') le_rfl

theorem repeated_attempt_limit (G : SimpleGraph (Fin n)) (base : Round n) (η : ℝ)
    (hp : 0 < η) (hp' : η ≤ 1)
    (conserve : ∀ ψ, evaluate G 1 base ψ = branchWeight ψ)
    (gain : ∀ ψ, η * branchWeight ψ ≤ evaluate G 0 base ψ)
    (ψ : WalkVector n) :
    Tendsto (fun k => successBy G (controller base) k [] ψ) atTop (𝓝 (branchWeight ψ)) := by
  apply tendsto_atTop_isLUB (success_monotone G (controller base) [] ψ)
  constructor
  · rintro _ ⟨k, rfl⟩
    exact (success_bounds G (controller base) k [] ψ).2
  · intro b hb
    have hb' : ∀ r : ℕ, (1-(1-η)^r) * branchWeight ψ ≤ b := by
      intro r
      exact (repeated_attempt G base η hp' conserve gain r [] ψ (by simp [decode])).trans
        (hb ⟨r * depth base, rfl⟩)
    have hpow : Tendsto (fun r : ℕ => (1-η)^r) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hp') (by linarith)
    have hlim : Tendsto (fun r : ℕ => (1-(1-η)^r) * branchWeight ψ)
        atTop (𝓝 (branchWeight ψ)) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).mul
        (tendsto_const_nhds (x := branchWeight ψ))
    exact le_of_tendsto hlim (Filter.Eventually.of_forall hb')

#print axioms repeated_attempt_limit

end Round

end E580
