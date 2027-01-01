import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

namespace E580

open Filter Topology

variable {U V W : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- Solve a finite-time correction equation locally once its strict derivative is known
    and its time-coordinate block is bijective. -/
theorem correction_local_section (F : U × V → W) (u₀ : U) (v₀ : V)
    (D : (U × V) →L[ℝ] W) (hD : HasStrictFDerivAt F D (u₀, v₀))
    (hzero : F (u₀, v₀) = 0) (htime : Function.Bijective fun v => D (0, v)) :
    ∃ s : U → V, s u₀ = v₀ ∧ ContinuousAt s u₀ ∧
      ∀ᶠ u in 𝓝 u₀, F (u, s u) = 0 := by
  let G := fun p : U × V => (p.1, F p)
  let K := (ContinuousLinearMap.fst ℝ U V).prod D
  have hsplit (u : U) (v : V) : D (u, v) = D (u, 0) + D (0, v) := by
    rw [← map_add]
    simp
  have hK : Function.Bijective K := by
    refine ⟨?_, ?_⟩
    · rintro ⟨u, v⟩ ⟨u', v'⟩ heq
      change (u, D (u, v)) = (u', D (u', v')) at heq
      have hu := congrArg Prod.fst heq
      dsimp at hu
      subst u'
      have hv := congrArg Prod.snd heq
      dsimp at hv
      rw [hsplit u v, hsplit u v'] at hv
      exact congrArg (Prod.mk u) (htime.1 (add_left_cancel hv))
    · rintro ⟨u, w⟩
      obtain ⟨v, hv⟩ := htime.2 (w - D (u, 0))
      change D (0, v) = w - D (u, 0) at hv
      refine ⟨(u, v), ?_⟩
      change (u, D (u, v)) = (u, w)
      rw [hsplit u v, hv, add_comm (D (u, 0)), sub_add_cancel]
  let e := ContinuousLinearEquiv.ofBijective K
    (LinearMap.ker_eq_bot.mpr hK.1) (LinearMap.range_eq_top.mpr hK.2)
  have hG : HasStrictFDerivAt G (e : U × V →L[ℝ] U × W) (u₀, v₀) := by
    change HasStrictFDerivAt G K (u₀, v₀)
    exact (ContinuousLinearMap.fst ℝ U V).hasStrictFDerivAt.prodMk hD
  let I := hG.localInverse G e (u₀, v₀)
  have hb : G (u₀, v₀) = (u₀, 0) := by simp [G, hzero]
  let s := fun u => (I (u, 0)).2
  have hbase : I (u₀, 0) = (u₀, v₀) := by
    rw [← hb]
    exact hG.localInverse_apply_image
  have hpoint : ContinuousAt I (u₀, 0) := by
    rw [← hb]
    exact hG.localInverse_continuousAt
  have hpair : ContinuousAt (fun u : U => (u, (0 : W))) u₀ :=
    continuousAt_id.prodMk continuousAt_const
  have hs : ContinuousAt (fun u : U => I (u, 0)) u₀ := hpoint.tendsto.comp hpair.tendsto
  refine ⟨s, congrArg Prod.snd hbase, hs.snd, ?_⟩
  have hright : ∀ᶠ y in 𝓝 (u₀, (0 : W)), G (I y) = y := by
    rw [← hb]
    exact hG.eventually_right_inverse
  filter_upwards [hpair.tendsto.eventually hright] with u hu
  have hfirst := congrArg Prod.fst hu
  have hsecond := congrArg Prod.snd hu
  change (I (u, 0)).1 = u at hfirst
  change F (I (u, 0)) = 0 at hsecond
  change F (u, (I (u, 0)).2) = 0
  calc
    F (u, (I (u, 0)).2) = F ((I (u, 0)).1, (I (u, 0)).2) :=
      congrArg (fun q => F (q, (I (u, 0)).2)) hfirst.symm
    _ = 0 := hsecond

/-- Select a finite stage of a convergent sequence and times solving the correction
    equation. A continuous output nonzero at the base pair is still nonzero there. -/
theorem correction_at_some_stage {Z : Type*} [NormedAddCommGroup Z]
    (F : U × V → W) (out : U × V → Z) (u₀ : U) (v₀ : V)
    (D : (U × V) →L[ℝ] W) (hD : HasStrictFDerivAt F D (u₀, v₀))
    (hzero : F (u₀, v₀) = 0) (htime : Function.Bijective fun v => D (0, v))
    (hout : ContinuousAt out (u₀, v₀)) (hne : out (u₀, v₀) ≠ 0)
    (z : ℕ → U) (hz : Tendsto z atTop (𝓝 u₀)) :
    ∃ n v, F (z n, v) = 0 ∧ out (z n, v) ≠ 0 := by
  obtain ⟨s, hs, hscont, hsF⟩ := correction_local_section F u₀ v₀ D hD hzero htime
  have hpair : ContinuousAt (fun u : U => (u, s u)) u₀ := continuousAt_id.prodMk hscont
  have hout' : ContinuousAt (fun u : U => out (u, s u)) u₀ := by
    have heq : (u₀, s u₀) = (u₀, v₀) := by rw [hs]
    exact hout.comp_of_eq hpair heq
  have hne' : out (u₀, s u₀) ≠ 0 := by simpa only [hs] using hne
  obtain ⟨n, hFn, hOn⟩ := (hz.eventually (hsF.and (hout'.eventually_ne hne'))).exists
  exact ⟨n, s (z n), hFn, hOn⟩

end E580

#print axioms E580.correction_local_section
#print axioms E580.correction_at_some_stage
