module
public import WignerSupplementVdCExpansionDot
public import WignerSupplementHighEnergyShiftDot
public import WignerSupplementInverseGeneratorIBPDot
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-! Exact assembly of (5.3): strong continuity of the relative unitaries,
Cauchy--Schwarz after the first difference, second square expansion,
and the actual two integrated square roots. The IBP majorant hypothesis
is the genuine remaining metaplectic differential/inverse bound input. -/

open MeasureTheory Set
open scoped InnerProductSpace Interval

namespace Wigner.SupplementPV

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem stronglyContinuous_unitary_varying_dot {A : Type*} [PseudoMetricSpace A]
    (U : A → H ≃ₗᵢ[ℂ] H) (hU : ∀ v, Continuous fun t => U t v)
    (f : A → H) (hf : Continuous f) : Continuous fun t => U t (f t) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  refine Metric.continuousAt_iff.mpr ?_
  intro ε hε
  obtain ⟨δ₁,hδ₁,hfδ⟩ := (Metric.continuousAt_iff (a := x)).mp hf.continuousAt (ε/2) (by positivity)
  obtain ⟨δ₂,hδ₂,hUδ⟩ := (Metric.continuousAt_iff (a := x)).mp
    (hU (f x)).continuousAt (ε/2) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro y hy
  have h₁ := hfδ (hy.trans_le (min_le_left _ _))
  have h₂ := hUδ (hy.trans_le (min_le_right _ _))
  calc
    _ ≤ dist (U y (f y)) (U y (f x)) + dist (U y (f x)) (U x (f x)) := dist_triangle _ _ _
    _ = dist (f y) (f x) + dist (U y (f x)) (U x (f x)) := by rw [(U y).isometry.dist_eq]
    _ < ε := by linarith

omit [CompleteSpace H] in
theorem stronglyContinuous_unitary_inverse_dot {A : Type*} [PseudoMetricSpace A]
    (U : A → H ≃ₗᵢ[ℂ] H) (hU : ∀ v, Continuous fun t => U t v) (v : H) :
    Continuous fun t => (U t).symm v := by
  apply continuous_iff_continuousAt.mpr
  intro x
  refine Metric.continuousAt_iff.mpr ?_
  intro ε hε
  obtain ⟨δ,hδ,hsmall⟩ := (Metric.continuousAt_iff (a := x)).mp
    (hU ((U x).symm v)).continuousAt ε hε
  refine ⟨δ,hδ,?_⟩
  intro y hy
  calc
    _ = dist (U y ((U y).symm v)) (U y ((U x).symm v)) := ((U y).isometry.dist_eq _ _).symm
    _ = dist v (U y ((U x).symm v)) := by rw [LinearIsometryEquiv.apply_symm_apply]
    _ = dist (U y ((U x).symm v)) (U x ((U x).symm v)) := by
      rw [LinearIsometryEquiv.apply_symm_apply, dist_comm]
    _ < ε := hsmall hy

omit [CompleteSpace H] in
theorem stronglyContinuous_relative_joint_dot
    (U : ℝ → H ≃ₗᵢ[ℂ] H) (hU : ∀ v, Continuous fun t => U t v) (v : H) :
    Continuous (fun p : ℝ×ℝ => relativeUnitaryDot U p.1 p.2 v) := by
  have hInv : ∀ w, Continuous (fun p : ℝ×ℝ => (U p.2).symm w) :=
    fun w => (stronglyContinuous_unitary_inverse_dot U hU w).comp continuous_snd
  exact stronglyContinuous_unitary_varying_dot (fun p : ℝ×ℝ => (U p.2).symm) hInv
    (fun p => U (p.2+p.1) v) ((hU v).comp (continuous_snd.add continuous_fst))

private theorem integral_eq_window₂_dot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (hs : ∀ x ∉ Icc (-2:ℝ) 2, f x=0) :
    (∫ x, f x) = ∫ x in (-2:ℝ)..2, f x := by
  rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero hs).symm

omit [CompleteSpace H] in
private theorem integrable_bump_relative_dot
    (U : ℝ → H ≃ₗᵢ[ℂ] H) (hU : ∀ v, Continuous fun t => U t v)
    (ψ : ℝ → ℂ) (hψ : Continuous ψ) (hs : ∀ t ∉ Icc (-2:ℝ) 2, ψ t=0)
    (h : ℝ) (v : H) :
    Integrable (fun t => shiftWeightDot ψ h t • relativeUnitaryDot U h t v) volume := by
  have hc : Continuous (fun t => shiftWeightDot ψ h t • relativeUnitaryDot U h t v) := (shiftWeight_continuous_dot ψ hψ h).smul
    ((stronglyContinuous_relative_joint_dot U hU v).comp (continuous_const.prodMk continuous_id))
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc : IsCompact (Icc (-2:ℝ) 2))
  intro t ht
  by_contra hn
  exact ht (by dsimp only; rw [shiftWeight_support_dot ψ hs h t hn,zero_smul])

noncomputable def relativeShiftIntegralDot
    (U : ℝ → H ≃ₗᵢ[ℂ] H) (ψ : ℝ → ℂ) (h : ℝ) (v : H) : H :=
  ∫ t, shiftWeightDot ψ h t • relativeUnitaryDot U h t v

omit [CompleteSpace H] in
theorem relativeShiftIntegral_continuous_dot
    (U : ℝ → H ≃ₗᵢ[ℂ] H) (hU : ∀ v, Continuous fun t => U t v)
    (ψ : ℝ → ℂ) (hψ : Continuous ψ) (hs : ∀ t ∉ Icc (-2:ℝ) 2, ψ t=0) (v : H) :
    Continuous fun h => relativeShiftIntegralDot U ψ h v := by
  have he (h : ℝ) : relativeShiftIntegralDot U ψ h v =
      ∫ t in (-2:ℝ)..2, shiftWeightDot ψ h t • relativeUnitaryDot U h t v :=
    integral_eq_window₂_dot _ (fun t ht => by rw [shiftWeight_support_dot ψ hs h t ht,zero_smul])
  simp_rw [he]
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  change Continuous (fun p : ℝ×ℝ => shiftWeightDot ψ p.1 p.2 • relativeUnitaryDot U p.1 p.2 v)
  apply Continuous.smul
  · unfold shiftWeightDot
    fun_prop
  · exact stronglyContinuous_relative_joint_dot U hU v

/-- The first Cauchy--Schwarz step retains the norm of the inner vector
integral.  This is essential for a second square, not a bound on the
absolute integrand before integration. -/
theorem first_shift_vector_bound_dot
    (U : ℝ → H ≃ₗᵢ[ℂ] H) (hU : ∀ v, Continuous fun t => U t v)
    (ψ : ℝ → ℂ) (hψ : Continuous ψ) (hs : ∀ t ∉ Icc (-2:ℝ) 2, ψ t=0)
    (a : ℝ) (v : H) (hv : ‖v‖ ≤ 1) :
    ‖∫ t, (ψ t*shiftCharacterDot a t) • U t v‖^2 ≤
      ∫ h in (-4:ℝ)..4, ‖relativeShiftIntegralDot U ψ h v‖ := by
  have h0 := oscillatory_unitary_shift_scalar_bound_dot U ψ a v hψ (hU v) hs
  have he (h : ℝ) :
      (∫ t, shiftWeightDot ψ h t * ⟪v,relativeUnitaryDot U h t v⟫_ℂ)
      = ⟪v,relativeShiftIntegralDot U ψ h v⟫_ℂ := by
    unfold relativeShiftIntegralDot
    simp_rw [← inner_smul_right]
    exact integral_inner (integrable_bump_relative_dot U hU ψ hψ hs h v) v
  simp_rw [he] at h0
  apply h0.trans
  have hc := relativeShiftIntegral_continuous_dot U hU ψ hψ hs v
  refine intervalIntegral.integral_mono_on (by norm_num)
    ((continuous_const.inner hc).norm.intervalIntegrable _ _) (hc.norm.intervalIntegrable _ _) ?_
  intro h hh
  calc
    _ ≤ ‖v‖*‖relativeShiftIntegralDot U ψ h v‖ := norm_inner_le_norm _ _
    _ ≤ 1*‖relativeShiftIntegralDot U ψ h v‖ := mul_le_mul_of_nonneg_right hv (norm_nonneg _)
    _ = _ := one_mul _

private theorem double_correlation_as_inner_dot
    (U : ℝ → H ≃ₗᵢ[ℂ] H) (hU : ∀ v, Continuous fun t => U t v)
    (ψ : ℝ → ℂ) (hψ : Continuous ψ) (hs : ∀ t ∉ Icc (-2:ℝ) 2, ψ t=0)
    (h k : ℝ) (v : H) :
    (∫ t, shiftWeightDot (shiftWeightDot ψ h) k t *
        ⟪v,relativeUnitaryDot (relativeUnitaryDot U h) k t v⟫_ℂ)
      = ⟪v,relativeShiftIntegralDot (relativeUnitaryDot U h) (shiftWeightDot ψ h) k v⟫_ℂ := by
  have hV (w : H) : Continuous fun t => relativeUnitaryDot U h t w :=
    (stronglyContinuous_relative_joint_dot U hU w).comp (continuous_const.prodMk continuous_id)
  unfold relativeShiftIntegralDot
  simp_rw [← inner_smul_right]
  exact integral_inner (integrable_bump_relative_dot (relativeUnitaryDot U h) hV
    (shiftWeightDot ψ h) (shiftWeight_continuous_dot ψ hψ h)
    (shiftWeight_support_dot ψ hs h) k v) v

/-- Final actual two-differencing assembly on a unit input vector.
The sole quantitative input is the true doubly shifted scalar matrix
coefficient estimate.  Set X=Nδ³ and use the physical differential and
inverse-generator IBP to supply hIBP. -/
theorem twice_differenced_high_energy_bound_dot
    (U : ℝ → H ≃ₗᵢ[ℂ] H) (hU : ∀ v, Continuous fun t => U t v)
    (ψ : ℝ → ℂ) (hψ : Continuous ψ) (hs : ∀ t ∉ Icc (-2:ℝ) 2, ψ t=0)
    (a X C : ℝ) (hX : 0 ≤ X) (hC : 0 ≤ C) (v : H) (hv : ‖v‖ ≤ 1)
    (hIBP : ∀ h k, h ∈ Icc (-4:ℝ) 4 → k ∈ Icc (-4:ℝ) 4 →
      ‖∫ t, shiftWeightDot (shiftWeightDot ψ h) k t *
        ⟪v,relativeUnitaryDot (relativeUnitaryDot U h) k t v⟫_ℂ‖ ≤
        C*vanDerCorputMajorantDot (X*|h| *|k|)) :
    ‖∫ t, (ψ t*shiftCharacterDot a t) • U t v‖ ≤
      √(√C)* (√(√(20:ℝ)*(26/3))*(1+X)^(-1/8:ℝ)) := by
  have hV (h : ℝ) (w : H) : Continuous fun t => relativeUnitaryDot U h t w :=
    (stronglyContinuous_relative_joint_dot U hU w).comp (continuous_const.prodMk continuous_id)
  have h₂ (h : ℝ) (hh : h ∈ Icc (-4:ℝ) 4) :
      ‖relativeShiftIntegralDot U ψ h v‖^2 ≤ C*firstShiftIntegralDot X h := by
    have hb := relative_double_shift_scalar_bound_dot U ψ h v hψ hs (hV h v)
    change ‖relativeShiftIntegralDot U ψ h v‖^2 ≤ _ at hb
    simp_rw [double_correlation_as_inner_dot U hU ψ hψ hs] at hb
    apply hb.trans
    unfold firstShiftIntegralDot
    rw [← intervalIntegral.integral_const_mul]
    have hc := relativeShiftIntegral_continuous_dot (relativeUnitaryDot U h) (hV h)
      (shiftWeightDot ψ h) (shiftWeight_continuous_dot ψ hψ h)
      (shiftWeight_support_dot ψ hs h) v
    refine intervalIntegral.integral_mono_on (by norm_num)
      ((continuous_const.inner hc).norm.intervalIntegrable _ _)
      (((vanDerCorputMajorant_continuous_dot.comp (by fun_prop)).const_mul C).intervalIntegrable _ _) ?_
    intro k hk
    rw [← double_correlation_as_inner_dot U hU ψ hψ hs]
    exact hIBP h k hh hk
  have h₁ := first_shift_vector_bound_dot U hU ψ hψ hs a v hv
  have h₃ : (∫ h in (-4:ℝ)..4, ‖relativeShiftIntegralDot U ψ h v‖) ≤
      √C * (∫ h in (-4:ℝ)..4, √(firstShiftIntegralDot X h)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by norm_num)
      ((relativeShiftIntegral_continuous_dot U hU ψ hψ hs v).norm.intervalIntegrable _ _)
      (((Real.continuous_sqrt.comp (firstShiftIntegral_continuous_dot X)).const_mul _).intervalIntegrable _ _) ?_
    intro h hh
    calc
      _ ≤ √(C*firstShiftIntegralDot X h) := Real.le_sqrt_of_sq_le (h₂ h hh)
      _ = _ := Real.sqrt_mul hC _
  calc
    _ ≤ √(√C * (∫ h in (-4:ℝ)..4, √(firstShiftIntegralDot X h))) :=
      Real.le_sqrt_of_sq_le (h₁.trans h₃)
    _ = √(√C)*twiceDifferencedScalarDot X := by
      rw [Real.sqrt_mul (Real.sqrt_nonneg C)]
      rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (twiceDifferencedScalar_bound_dot hX) (Real.sqrt_nonneg _)

#print axioms stronglyContinuous_unitary_varying_dot
#print axioms stronglyContinuous_unitary_inverse_dot
#print axioms stronglyContinuous_relative_joint_dot
#print axioms relativeShiftIntegral_continuous_dot
#print axioms first_shift_vector_bound_dot
#print axioms twice_differenced_high_energy_bound_dot

end Wigner.SupplementPV

