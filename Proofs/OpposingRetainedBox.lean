module
public import OpposingRetainedTransfer

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set

theorem retained_eigenvalue_continuous (ℓ : ℕ) :
    Continuous (angularExponentialEigenvalue ℓ) := by
  have hK : Continuous angularExponentialKernel := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    change Continuous (fun p : ℂ × (TubeSphere × TubeSphere) => Complex.exp (p.1*angularDotKernel p.2))
    exact (continuous_fst.mul (angularDotKernel.continuous.comp continuous_snd)).cexp
  exact (angularHalfCoefficientCLM ℓ).continuous.comp hK

theorem retained_gaussian_continuous (b σ τ t K : ℝ) (ℓ : ℕ) :
    Continuous (fun p : ℝ × ℝ => retainedRadialGaussian b σ τ t K p.1 p.2 ℓ) := by
  have hℓ := retained_eigenvalue_continuous ℓ
  unfold retainedRadialGaussian
  fun_prop

theorem retained_ratio_box {e : ℝ} (a : UnequalGeometry e) (left : Bool)
    {E₁ C₁ C₀ : ℝ} (hE : a.E < E₁) (hC : C₁ < C₀) (hBox : C₀ ≤ a.M₀^2) (ε : ℝ) :
    let E := retainedRatioPanel a.E a.ρ left ε E₁ C₁ C₀
    (∀ p, |E p| ≤ 1) ∧ ∀ U V : ℝ, 0 < U → 0 < V → E (U,V) ≠ 0 → U < a.W^2 ∧ V < a.W^2 := by
  intro E
  have h (x : ℝ) : |Real.smoothTransition x| ≤ 1 := by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg x)]
    exact Real.smoothTransition.le_one _
  constructor
  · intro p
    unfold E retainedRatioPanel retainedEnergyShell retainedEnergyRatio
    rw [abs_mul,abs_mul]
    refine (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) ?_).trans
      ((mul_le_of_le_one_right (abs_nonneg _) (h _)).trans (h _))
    split <;> exact h _
  · intro U V hU hV hE'
    have hS : retainedEnergyShell a.E E₁ C₁ C₀ (U,V) ≠ 0 :=
      left_ne_zero_of_mul (show retainedEnergyShell a.E E₁ C₁ C₀ (U,V)*_ ≠ 0 from hE')
    have hw := pow_le_pow_left₀ (zero_le_one.trans a.hM1) (a.hM.trans a.hW).le 2
    have hu : U+V ≤ a.W^2 := (retainedEnergy_shell_guard hE hC hS).2.trans (hBox.trans hw)
    constructor <;> linarith

/-- A compact radial mask removes the auxiliary open box from both
energy variables. This is an identity for the original measures. -/
theorem retained_uv_box {W : ℝ} {F : ℝ × ℝ → ℂ} (hF : Continuous F)
    (h : ∀ U V : ℝ, 0 < U → 0 < V → F (U,V) ≠ 0 → U < W^2 ∧ V < W^2) :
    (∫ U in Ioi (0:ℝ), ∫ V in Ioi (0:ℝ), F (U,V)) =
      ∫ p, F p ∂retainedUVMeasure W := by
  have hi : Integrable F (retainedUVMeasure W) := by
    unfold retainedUVMeasure
    rw [Measure.prod_restrict]
    exact (hF.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  unfold retainedUVMeasure
  rw [integral_prod F hi]
  have hs : Ioo (0:ℝ) (W^2) ⊆ Ioi (0:ℝ) := fun _ hu => hu.1
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hs ?_).trans ?_
  · intro U hU
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro V hV
    by_contra hn
    exact hU.2 ⟨hU.1,(h U V hU.1 hV hn).1⟩
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro U hU
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hs
    intro V hV
    by_contra hn
    exact hV.2 ⟨hV.1,(h U V hU.1 hV.1 hn).2⟩

#print axioms retained_eigenvalue_continuous
#print axioms retained_gaussian_continuous
#print axioms retained_ratio_box
#print axioms retained_uv_box
end Wigner.Opposing.Tube
