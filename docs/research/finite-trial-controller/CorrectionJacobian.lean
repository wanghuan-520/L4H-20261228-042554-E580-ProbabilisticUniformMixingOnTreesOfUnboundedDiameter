import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Block

namespace E580

open Module

variable {ι : Type*}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Apply the rank-one corrections with index list `js` in chronological order. -/
noncomputable def applySuffix (b : Basis ι ℝ E) (f : ι → E →ₗ[ℝ] ℝ)
    (js : List ι) (y : E) : E :=
  js.foldl (fun v j => v - f j v • b j) y

lemma repr_applySuffix (b : Basis ι ℝ E) (f : ι → E →ₗ[ℝ] ℝ)
    (js : List ι) (y : E) (k : ι) (hk : k ∉ js) :
    b.repr (applySuffix b f js y) k = b.repr y k := by
  induction js generalizing y with
  | nil => rfl
  | cons j js ih =>
    have hkj : k ≠ j := fun h => hk (by simp [h])
    have htail : k ∉ js := fun h => hk (List.mem_cons_of_mem j h)
    change b.repr (applySuffix b f js (y - f j y • b j)) k = _
    rw [ih _ htail]
    simp [Ne.symm hkj]

variable [Fintype ι] [LinearOrder ι]

/-- Once differentiation identifies the time columns, the suffix projections make the
    coordinate matrix triangular with the same nonzero diagonal as the column scalars. -/
theorem correctionJacobian_det (b : Basis ι ℝ E)
    (f : ι → E →ₗ[ℝ] ℝ) (suffix : ι → List ι)
    (hsuffix : ∀ i j, j ∈ suffix i → i < j)
    (d : ι → ℝ) (J : (ι → ℝ) →ₗ[ℝ] E)
    (hcolumn : ∀ i, J (Pi.basisFun ℝ ι i) = d i • applySuffix b f (suffix i) (b i)) :
    (LinearMap.toMatrix (Pi.basisFun ℝ ι) b J).det = ∏ i, d i := by
  let M := LinearMap.toMatrix (Pi.basisFun ℝ ι) b J
  have hentry (i k : ι) (hk : k ≤ i) :
      M k i = if i = k then d i else 0 := by
    have hnotmem : k ∉ suffix i := fun h => (not_lt_of_ge hk) (hsuffix i k h)
    simp only [M, LinearMap.toMatrix_apply, hcolumn, map_smul, Finsupp.smul_apply, smul_eq_mul]
    rw [repr_applySuffix b f _ _ _ hnotmem]
    simp [Finsupp.single_apply, mul_ite]
  have htri : M.IsLowerTriangular := by
    intro k i hki
    have hlt : k < i := hki
    rw [hentry i k hlt.le, ite_eq_right (ne_of_gt hlt)]
  change M.det = _
  rw [Matrix.det_of_isLowerTriangular M htri]
  exact Finset.prod_congr rfl (fun i _ => by simp [hentry i i le_rfl])

/-- The correction derivative has a continuous linear inverse whenever each crossing
    coefficient is nonzero. The premises use time axes in their ordered coordinate basis. -/
theorem correctionJacobian_bijective (b : Basis ι ℝ E)
    (f : ι → E →ₗ[ℝ] ℝ) (suffix : ι → List ι)
    (hsuffix : ∀ i j, j ∈ suffix i → i < j)
    (d : ι → ℝ) (hd : ∀ i, d i ≠ 0) (J : (ι → ℝ) →L[ℝ] E)
    (hcolumn : ∀ i, J (Pi.basisFun ℝ ι i) = d i • applySuffix b f (suffix i) (b i)) :
    Function.Bijective J := by
  let M := LinearMap.toMatrix (Pi.basisFun ℝ ι) b J.toLinearMap
  have hdet : IsUnit M.det := by
    change IsUnit ((LinearMap.toMatrix (Pi.basisFun ℝ ι) b J.toLinearMap).det)
    rw [correctionJacobian_det b f suffix hsuffix d J.toLinearMap hcolumn]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun i _ => hd i))
  have hu : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr hdet
  have hcomp (v : ι → ℝ) : M.mulVec v = b.equivFun (J v) := by
    have hv : (⇑((Pi.basisFun ℝ ι).repr v) : ι → ℝ) = v := by ext i; simp only [Pi.basisFun_repr]
    rw [← hv] at ⊢
    conv_rhs => rw [hv]
    exact LinearMap.toMatrix_mulVec_repr (Pi.basisFun ℝ ι) b J.toLinearMap v
  refine ⟨?_, ?_⟩
  · intro x y h
    apply Matrix.mulVec_injective_iff_isUnit.mpr hu
    simp only [hcomp, h]
  · intro y
    obtain ⟨x, hx⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hu (b.equivFun y)
    exact ⟨x, b.equivFun.injective (by simpa only [hcomp] using hx)⟩

/-- The inverse is continuous, so the time derivative can be used in the implicit
    function theorem. -/
noncomputable def correctionJacobianEquiv (b : Basis ι ℝ E)
    (f : ι → E →ₗ[ℝ] ℝ) (suffix : ι → List ι)
    (hsuffix : ∀ i j, j ∈ suffix i → i < j)
    (d : ι → ℝ) (hd : ∀ i, d i ≠ 0) (J : (ι → ℝ) →L[ℝ] E)
    (hcolumn : ∀ i, J (Pi.basisFun ℝ ι i) = d i • applySuffix b f (suffix i) (b i)) :
    (ι → ℝ) ≃L[ℝ] E :=
  letI : FiniteDimensional ℝ E := Module.Finite.of_basis b
  (LinearEquiv.ofBijective J.toLinearMap
    (correctionJacobian_bijective b f suffix hsuffix d hd J hcolumn)).toContinuousLinearEquiv

section Crossing

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The term with the differentiated normal drops out where the base input is orthogonal
    to the normal. The remaining scalar is the negative normal velocity paired with
    the base input. -/
theorem crossingProjection_hasDerivAt (v : ℝ → H) {t : ℝ} {v' x : H}
    (hv : HasDerivAt v v' t) (hperp : inner ℝ (v t) x = 0) (α : ℝ) :
    HasDerivAt (fun s => α • x - inner ℝ (v s) (α • x) • v s)
      ((-α * inner ℝ v' x) • v t) t := by
  have hinner := hv.inner ℝ (hasDerivAt_const t (α • x))
  have hsmul := HasDerivAt.smul hinner hv
  have hfull := hsmul.const_sub (α • x)
  simpa [inner_smul_right, hperp, neg_smul] using hfull

/-- Identify a time column from its slice. The map `Q` represents the fixed
    projections applied after the varying projection, including any output restriction. -/
theorem correctionJacobian_column (F : (ι → ℝ) → E) (T : ι → ℝ)
    (J : (ι → ℝ) →L[ℝ] E) (hJ : HasFDerivAt F J T)
    (i : ι) (Q : H →L[ℝ] E) (v : ℝ → H) {v' x : H}
    (hv : HasDerivAt v v' (T i)) (hperp : inner ℝ (v (T i)) x = 0) (α : ℝ)
    (hslice : ∀ s, F (T + (s - T i) • Pi.basisFun ℝ ι i) =
      Q (α • x - inner ℝ (v s) (α • x) • v s)) :
    J (Pi.basisFun ℝ ι i) = (-α * inner ℝ v' x) • Q (v (T i)) := by
  have hline : HasDerivAt (fun s => T + (s - T i) • Pi.basisFun ℝ ι i)
      (Pi.basisFun ℝ ι i) (T i) := by
    simpa using (((hasDerivAt_id' (T i)).sub_const (T i)).smul_const
      (Pi.basisFun ℝ ι i)).const_add T
  have hdir := hJ.comp_hasDerivAt_of_eq (T i) hline (by simp)
  have hfun : F ∘ (fun s => T + (s - T i) • Pi.basisFun ℝ ι i) =
      Q ∘ (fun s => α • x - inner ℝ (v s) (α • x) • v s) := funext hslice
  rw [hfun] at hdir
  have hproj := Q.hasFDerivAt.comp_hasDerivAt (T i)
    (crossingProjection_hasDerivAt v hv hperp α)
  simpa only [map_smul] using hdir.unique hproj

end Crossing

end E580

#print axioms E580.correctionJacobian_det
#print axioms E580.correctionJacobian_bijective
#print axioms E580.correctionJacobianEquiv
#print axioms E580.crossingProjection_hasDerivAt
#print axioms E580.correctionJacobian_column
