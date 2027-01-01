import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus

namespace E580

variable {ι : Type*}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The negative-outcome operation with normal `v`. It is an orthogonal projection
    when `v` has unit norm. -/
noncomputable def rejectNormal (v : H) : H →L[ℝ] H :=
  ContinuousLinearMap.id ℝ H - (innerSL ℝ v).smulRight v

@[simp] theorem rejectNormal_apply (v y : H) :
    rejectNormal v y = y - inner ℝ v y • v := by
  simp [rejectNormal, innerSL_apply_apply]

/-- Chronological application of negative-outcome operations with independent times. -/
noncomputable def correctionWord (v : ℝ → H) (times : ι → ℝ) :
    List ι → H →L[ℝ] H
  | [] => ContinuousLinearMap.id ℝ H
  | i :: js => (correctionWord v times js).comp (rejectNormal (v (times i)))

lemma correctionWord_append (v : ℝ → H) (times : ι → ℝ) (xs ys : List ι) (z : H) :
    correctionWord v times (xs ++ ys) z =
      correctionWord v times ys (correctionWord v times xs z) := by
  induction xs generalizing z with
  | nil => rfl
  | cons i xs ih => exact ih _

lemma correctionWord_fixed (v : ℝ → H) (times : ι → ℝ) (js : List ι) (z : H)
    (hfixed : ∀ i ∈ js, inner ℝ (v (times i)) z = 0) :
    correctionWord v times js z = z := by
  induction js with
  | nil => rfl
  | cons i js ih =>
    change correctionWord v times js (rejectNormal (v (times i)) z) = z
    rw [rejectNormal_apply, hfixed i List.mem_cons_self, zero_smul, sub_zero]
    exact ih (fun j hj => hfixed j (List.mem_cons_of_mem i hj))

lemma correctionWord_congr (v : ℝ → H) {t t' : ι → ℝ} (js : List ι)
    (h : ∀ i ∈ js, t i = t' i) :
    correctionWord v t js = correctionWord v t' js := by
  induction js with
  | nil => rfl
  | cons i js ih =>
    simp only [correctionWord, h i List.mem_cons_self, ih (fun j hj => h j (List.mem_cons_of_mem i hj))]

/-- Fix all coordinates except the selected time. The earlier projections fix the
    base input, and the later factors form a single continuous linear map. -/
theorem correctionWord_slice [DecidableEq ι] (v : ℝ → H) (T : ι → ℝ)
    (earlier tail : List ι) (i : ι) (hpre : i ∉ earlier) (htail : i ∉ tail)
    (z : H) (horth : ∀ j ∈ earlier, inner ℝ (v (T j)) z = 0) (s : ℝ) :
    correctionWord v (Function.update T i s) (earlier ++ i :: tail) z =
      correctionWord v T tail (rejectNormal (v s) z) := by
  rw [correctionWord_append]
  have hpre' : correctionWord v (Function.update T i s) earlier = correctionWord v T earlier := by
    apply correctionWord_congr
    intro j hj
    have hji : j ≠ i := fun e => hpre (e ▸ hj)
    exact Function.update_of_ne hji s T
  have htail' : correctionWord v (Function.update T i s) tail = correctionWord v T tail := by
    apply correctionWord_congr
    intro j hj
    have hji : j ≠ i := fun e => htail (e ▸ hj)
    exact Function.update_of_ne hji s T
  rw [hpre', correctionWord_fixed v T earlier z horth]
  simp [correctionWord, htail']

/-- Smoothness is preserved for each finite word, including jointly varying initial
    states and times. -/
theorem correctionWord_contDiff {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (v : ℝ → H) (hv : ContDiff ℝ 1 v) (times : U → ι → ℝ)
    (ht : ∀ j, ContDiff ℝ 1 fun u => times u j) (js : List ι)
    (z : U → H) (hz : ContDiff ℝ 1 z) :
    ContDiff ℝ 1 fun u => correctionWord v (times u) js (z u) := by
  induction js generalizing z with
  | nil => exact hz
  | cons i js ih =>
    have hnorm := hv.comp (ht i)
    have hstep := hz.sub ((hnorm.inner ℝ hz).smul hnorm)
    exact ih (fun u => rejectNormal (v (times u i)) (z u)) (by simpa using hstep)

/-- The joint initial-state and time map remains strictly differentiable after a
    fixed continuous linear output projection. -/
theorem correctionWord_hasStrictFDerivAt [Fintype ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (v : ℝ → H)
    (hv : ContDiff ℝ 1 v) (js : List ι) (p : H →L[ℝ] E) (base : H × (ι → ℝ)) :
    HasStrictFDerivAt
      (fun q : H × (ι → ℝ) => p (correctionWord v q.2 js q.1))
      (fderiv ℝ (fun q : H × (ι → ℝ) => p (correctionWord v q.2 js q.1)) base) base := by
  have hword : ContDiff ℝ 1 fun q : H × (ι → ℝ) => correctionWord v q.2 js q.1 :=
    correctionWord_contDiff v hv Prod.snd
      (fun i => (contDiff_apply ℝ (fun _ : ι => ℝ) i).comp contDiff_snd)
      js Prod.fst contDiff_fst
  exact (p.contDiff.comp hword).contDiffAt.hasStrictFDerivAt (by decide)

end E580

#print axioms E580.correctionWord_slice
#print axioms E580.correctionWord_contDiff
#print axioms E580.correctionWord_hasStrictFDerivAt
