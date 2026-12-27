module
public import OvalFlatGaussianContour

@[expose] public section

/-! The leading scaled coefficient of the two-carrier Gaussian integral. -/
noncomputable section
namespace Wigner.Oval
open Real Filter Set Topology MeasureTheory

variable {F : ℂ → ℂ} {l T : ℝ}

/-- Gaussian concentration on a compact segment for a jointly continuous amplitude. -/
theorem tendsto_flatGaussian_segment {G : ℝ × ℝ → ℂ} (hG : Continuous G) (hT : 0 < T) :
    Tendsto (fun σ : ℝ => (σ:ℂ)⁻¹ *
      ∫ x : ℝ in -T..T, (exp (-((x/σ)^2)) : ℂ) * G (σ,x))
      (𝓝[>] 0) (𝓝 (((√π:ℝ):ℂ) * G (0,0))) := by
  let g := fun w : ℝ => exp (-1*w^2)
  have hg : Integrable g := integrable_exp_neg_mul_sq one_pos
  let S := fun σ : ℝ => (fun w : ℝ => σ*w) ⁻¹' (Ioc (-T) T)
  let H := fun (σ : ℝ) => (S σ).indicator (fun w => (g w:ℂ)*G (σ,σ*w))
  let H₀ := fun w => (g w:ℂ)*G (0,0)
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hG.continuousOn (s := Icc 0 1 ×ˢ Icc (-T) T))
  have hc : 0 ≤ C := (norm_nonneg _).trans
    (hC (0,0) ⟨⟨le_rfl,zero_le_one⟩,⟨(neg_lt_zero.mpr hT).le,hT.le⟩⟩)
  have hmeas : ∀ᶠ σ in 𝓝[>] (0:ℝ), AEStronglyMeasurable (H σ) volume := by
    refine Eventually.of_forall fun σ => ?_
    have hh : Continuous (fun w : ℝ => (g w:ℂ)*G (σ,σ*w)) := by unfold g; fun_prop
    exact hh.aestronglyMeasurable.indicator (measurableSet_Ioc.preimage (by fun_prop))
  have hdom : ∀ᶠ σ in 𝓝[>] (0:ℝ), ∀ᵐ w : ℝ, ‖H σ w‖ ≤ g w*C := by
    filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds (show (0:ℝ)<1 by norm_num)).filter_mono
      nhdsWithin_le_nhds] with σ hσ hσ'
    refine ae_of_all _ fun w => ?_
    have hgp : 0 < g w := exp_pos _
    unfold H
    by_cases h : w ∈ S σ
    · have hw : σ*w ∈ Ioc (-T) T := h
      rw [indicator_of_mem h,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hgp]
      exact mul_le_mul_of_nonneg_left (hC (σ,σ*w)
        ⟨⟨(show 0 < σ from hσ).le,hσ'.le⟩,Ioc_subset_Icc_self hw⟩) hgp.le
    · rw [indicator_of_notMem h,norm_zero]
      exact mul_nonneg hgp.le hc
  have hlim (w : ℝ) : Tendsto (fun σ => H σ w) (𝓝[>] 0) (𝓝 (H₀ w)) := by
    have ht : Tendsto (fun σ : ℝ => σ*w) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0)
        ((tendsto_id (x := 𝓝 (0:ℝ))).mul_const w))
    have hlim' := hG.continuousAt.tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0)
        (tendsto_id (x := 𝓝 (0:ℝ))) |>.prodMk_nhds ht)
    refine (hlim'.const_mul (g w:ℂ)).congr' ?_
    filter_upwards [ht.eventually (Ioc_mem_nhds (neg_lt_zero.mpr hT) hT)] with σ hs
    exact (indicator_of_mem (show w ∈ S σ from hs) (fun t => (g t:ℂ)*G (σ,σ*t))).symm
  have h := tendsto_integral_filter_of_dominated_convergence (fun w => g w*C)
    hmeas hdom (hg.mul_const C) (ae_of_all _ hlim)
  have hmass : (∫ w : ℝ, H₀ w) = ((√π:ℝ):ℂ) * G (0,0) := by
    unfold H₀ g
    rw [integral_mul_const,integral_complex_ofReal,integral_gaussian,div_one]
  rw [hmass] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hs : 0 < σ := hσ
  let K := (Ioc (-T) T).indicator (fun x : ℝ => (exp (-((x/σ)^2)):ℂ) * G (σ,x))
  have he (w : ℝ) : H σ w = K (σ*w) := by
    unfold H K
    by_cases hsw : σ*w ∈ Ioc (-T) T
    · rw [indicator_of_mem (show w ∈ S σ from hsw),indicator_of_mem hsw,
        mul_div_cancel_left₀ _ hs.ne']
      simp only [g,neg_one_mul]
    · rw [indicator_of_notMem (show w ∉ S σ from hsw),indicator_of_notMem hsw]
  simp_rw [he]
  rw [Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hs),Complex.real_smul,Complex.ofReal_inv,
    intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  unfold K
  rw [integral_indicator measurableSet_Ioc]

/-- Scaled contour asymptotic. The carrier midpoint is positive, the
displacement is any real number, and the graph function is real on ℝ. -/
theorem tendsto_scaled_flatGaussianPair (hF : Differentiable ℂ F)
    (hr : ∀ x : ℝ, (F x).im = 0) (hl : 0 < l) (d : ℝ) :
    Tendsto (fun σ : ℝ => (σ:ℂ)⁻¹ * ∫ v : ℝ, flatGaussianPair F l d σ v)
      (𝓝[>] 0) (𝓝 (((√π:ℝ):ℂ) *
        (Complex.exp (2*(l:ℂ)*F ((d:ℂ)*Complex.I)) / (2*(l:ℂ))))) := by
  let T := √(2*(d^2+l^2+1))
  have ht : 0 < T := by unfold T; positivity
  have hT : 2*(d^2+l^2+1) ≤ T^2 := by unfold T; rw [sq_sqrt (by positivity)]
  let G := fun p : ℝ × ℝ => flatJ l p.1 (F ((p.2:ℂ)+(d:ℂ)*Complex.I))
  have hG : Continuous G := by
    have hc := hF.continuous
    exact (continuous_flatJ hl).comp (f := fun p : ℝ × ℝ =>
      (p.1,F ((p.2:ℂ)+(d:ℂ)*Complex.I))) (by fun_prop)
  have h := (tendsto_flatGaussianPair_shift hF hr hl hT ht).add
    (tendsto_flatGaussian_segment hG ht)
  have he : G (0,0) = Complex.exp (2*(l:ℂ)*F ((d:ℂ)*Complex.I)) / (2*(l:ℂ)) := by
    simp only [G,Complex.ofReal_zero,zero_add,flatJ_zero hl]
  rw [he,zero_add] at h
  refine h.congr fun σ => ?_
  have hpair (x : ℝ) : flatGaussianPair F l d σ ((x:ℂ)+(d:ℂ)*Complex.I) =
      (exp (-((x/σ)^2)):ℂ)*G (σ,x) := by
    simp only [flatGaussianPair,add_sub_cancel_right,G,Complex.ofReal_exp,
      Complex.ofReal_neg,Complex.ofReal_pow,Complex.ofReal_div]
  simp_rw [hpair]
  exact sub_add_cancel _ _

theorem tendsto_scaled_flatGaussianPair_polynomial (k : ℕ) (A x : ℝ)
    (hl : 0 < l) (d : ℝ) :
    Tendsto (fun σ : ℝ => (σ:ℂ)⁻¹ * ∫ v : ℝ,
      flatGaussianPair (fun z => (A:ℂ)*((x:ℂ)+z)^k) l d σ v)
      (𝓝[>] 0) (𝓝 (((√π:ℝ):ℂ) *
        (Complex.exp (2*(l:ℂ)*((A:ℂ)*((x:ℂ)+(d:ℂ)*Complex.I)^k)) / (2*(l:ℂ))))) := by
  apply tendsto_scaled_flatGaussianPair (F := fun z => (A:ℂ)*((x:ℂ)+z)^k) _ _ hl d
  · fun_prop
  · intro u
    rw [← Complex.ofReal_add,← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_im]

#print axioms tendsto_flatGaussian_segment
#print axioms tendsto_scaled_flatGaussianPair
#print axioms tendsto_scaled_flatGaussianPair_polynomial
end Wigner.Oval
