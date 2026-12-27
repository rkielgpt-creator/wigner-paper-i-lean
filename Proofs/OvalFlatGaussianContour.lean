module
public import OvalFlatGaussianPair
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

/-! Horizontal contour shift, with the vertical contributions vanishing
after Gaussian rescaling. -/
noncomputable section
namespace Wigner.Oval
open Real Filter Set Topology MeasureTheory

variable {F : ℂ → ℂ} {l d σ T : ℝ}

/-- On either vertical side the exponential costs at most σ², including
when the displacement is negative. -/
private theorem flatGaussianPair_vertical_exp (hσ : 0 < σ) (hT : d^2+1 ≤ T^2)
    {y : ℝ} (hy : y ∈ uIoc 0 d) :
    exp ((((T:ℂ)+(y:ℂ)*Complex.I).im - d)^2 / σ^2
      - ((T:ℂ)+(y:ℂ)*Complex.I).re^2 / σ^2) ≤ σ^2 := by
  have h : (y-d)^2 ≤ d^2 := by
    rcases mem_uIoc.mp hy with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · nlinarith only [mul_nonneg h1.le (sub_nonneg.mpr h2),sq_nonneg y]
    · nlinarith only [mul_nonneg (neg_nonneg.mpr h2) (sub_nonneg.mpr h1.le),sq_nonneg y]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_im,
    Complex.ofReal_re,Complex.I_im,Complex.I_re,mul_zero,mul_one,sub_zero,zero_add,add_zero]
  rw [← sub_div,← neg_sub]
  exact flatGaussianPair_scale_exp hσ (by linarith)

theorem tendsto_flatGaussianPair_vertical (hF : Differentiable ℂ F) (hl : 0 < l)
    (hT : d^2+1 ≤ T^2) :
    Tendsto (fun σ : ℝ => (σ:ℂ)⁻¹ * ∫ y : ℝ in 0..d,
      flatGaussianPair F l d σ ((T:ℂ)+(y:ℂ)*Complex.I)) (𝓝[>] 0) (𝓝 0) := by
  have h : Continuous (fun p : ℝ × ℝ =>
      flatJ l p.1 (F ((T:ℂ)+(p.2:ℂ)*Complex.I))) := by
    have hc := hF.continuous
    exact (continuous_flatJ hl).comp (f := fun p : ℝ × ℝ =>
      (p.1,F ((T:ℂ)+(p.2:ℂ)*Complex.I))) (by fun_prop)
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_uIcc).exists_bound_of_continuousOn
    (h.continuousOn (s := (Icc 0 1) ×ˢ (uIcc 0 d)))
  have hlim : Tendsto (fun σ : ℝ => σ*(C*|d|)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0)
      ((tendsto_id (x := 𝓝 (0:ℝ))).mul_const (C*|d|)))
  apply squeeze_zero_norm' _ hlim
  filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds (show (0:ℝ)<1 by norm_num)).filter_mono
    nhdsWithin_le_nhds] with σ hσ hσ'
  have hs : 0 < σ := hσ
  have hb (y : ℝ) (hy : y ∈ uIoc 0 d) :
      ‖flatGaussianPair F l d σ ((T:ℂ)+(y:ℂ)*Complex.I)‖ ≤ σ^2*C := by
    rw [flatGaussianPair_norm,sub_div]
    exact mul_le_mul (flatGaussianPair_vertical_exp hs hT hy)
      (hC (σ,y) ⟨⟨hs.le,hσ'.le⟩,uIoc_subset_uIcc hy⟩) (norm_nonneg _) (sq_nonneg _)
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
  apply (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_of_norm_le_const hb)
    (inv_nonneg.mpr hs.le)).trans_eq
  rw [sub_zero]
  field_simp

/-- The finite Cauchy rectangle identity has the correct signs for both
orders of the horizontal lines. -/
private theorem flatGaussianPair_rectangle (hF : Differentiable ℂ F)
    (hl : 0 < l) (T d σ : ℝ) :
    (∫ x : ℝ in -T..T, flatGaussianPair F l d σ x) =
      (∫ x : ℝ in -T..T, flatGaussianPair F l d σ ((x:ℂ)+(d:ℂ)*Complex.I)) +
      Complex.I * (∫ y : ℝ in 0..d, flatGaussianPair F l d σ ((-T:ℝ)+(y:ℂ)*Complex.I)) -
      Complex.I * (∫ y : ℝ in 0..d, flatGaussianPair F l d σ ((T:ℂ)+(y:ℂ)*Complex.I)) := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (flatGaussianPair F l d σ) ((-T:ℝ):ℂ) ((T:ℂ)+(d:ℂ)*Complex.I)
    (differentiable_flatGaussianPair hF hl d σ).differentiableOn
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_im,
    Complex.ofReal_re,Complex.I_im,Complex.I_re,zero_mul,mul_zero,mul_one,sub_zero,zero_add,add_zero,
    Complex.ofReal_zero,smul_eq_mul] at h
  linear_combination h

theorem tendsto_flatGaussianPair_shift (hF : Differentiable ℂ F)
    (hr : ∀ x : ℝ, (F x).im = 0) (hl : 0 < l)
    (hT : 2*(d^2+l^2+1) ≤ T^2) (hTp : 0 < T) :
    Tendsto (fun σ : ℝ =>
      (σ:ℂ)⁻¹ * (∫ v : ℝ, flatGaussianPair F l d σ v) -
      (σ:ℂ)⁻¹ * ∫ x : ℝ in -T..T, flatGaussianPair F l d σ ((x:ℂ)+(d:ℂ)*Complex.I))
      (𝓝[>] 0) (𝓝 0) := by
  have hV : d^2 + 1 ≤ T^2 := by nlinarith
  have hL := tendsto_flatGaussianPair_vertical hF hl
    (show d^2 + 1 ≤ (-T)^2 by rwa [neg_sq])
  have hR := tendsto_flatGaussianPair_vertical hF hl hV
  have h := (tendsto_flatGaussianPair_tail hr hT hTp).add
    ((hL.sub hR).const_mul Complex.I)
  rw [sub_zero,mul_zero,add_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hs
  have hi := integrable_flatGaussianPair hF hr hl hs d
  have he := integral_add_compl (s := Ioc (-T) T) measurableSet_Ioc hi
  rw [← intervalIntegral.integral_of_le (by linarith : -T ≤ T),
    flatGaussianPair_rectangle hF hl T d σ] at he
  rw [← he]
  ring

#print axioms tendsto_flatGaussianPair_vertical
#print axioms tendsto_flatGaussianPair_shift
end Wigner.Oval
