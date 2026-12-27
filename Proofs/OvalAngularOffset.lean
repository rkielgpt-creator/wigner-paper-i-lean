module
public import OvalAngularTangent

@[expose] public section

/-! The two-scale exterior comparison at a point with one-sided tangents. -/
noncomputable section
namespace Wigner.Oval
open Real MeasureTheory Set Filter Topology Wigner.Fock
open scoped NNReal Pointwise

/-- The difference of Cauchy kernels evaluated at two exterior radial offsets. -/
def angularOffsetPair (s : ℝ → ℝ) (θ d t : ℝ) : ℂ :=
  (radialMomentCurve s t - angularOffset s θ d 1)⁻¹ -
    (radialMomentCurve s t - angularOffset s θ d 2)⁻¹

variable {s : ℝ → ℝ} {θ σ x : ℝ} {z : ℂ}

private theorem angular_offset_pointwise (hz : z.im ≠ 0) (hx : 0 < x)
    (hv : Tendsto (fun h : ℝ => (radialMomentCurve s (θ+σ*h) - radialMomentCurve s θ) / (h:ℂ))
      (𝓝[>] 0) (𝓝 (Complex.exp (θ*Complex.I) * z))) :
    Tendsto (fun d : ℝ => (d:ℂ) * angularOffsetPair s θ d (θ+σ*(d*x)))
      (𝓝[>] 0) (𝓝 (angularTangentKernel z x / Complex.exp (θ*Complex.I))) := by
  let E := Complex.exp (θ*Complex.I)
  let v := radialMomentCurve s
  have hd : Tendsto (fun d : ℝ => d*x) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [zero_mul,id_eq] using (tendsto_id.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0))).mul_const x
    · filter_upwards [self_mem_nhdsWithin] with d hd'
      exact mul_pos hd' hx
  have hs : Tendsto (fun d : ℝ => (v (θ+σ*(d*x)) - v θ) / (d:ℂ))
      (𝓝[>] 0) (𝓝 (E*z*x)) := by
    apply ((hv.comp hd).mul_const (x:ℂ)).congr'
    filter_upwards with d
    rw [Function.comp_apply, Complex.ofReal_mul, div_mul_eq_div_div, div_mul_cancel₀ _
      (Complex.ofReal_ne_zero.mpr hx.ne')]
  have hi (a : ℝ) : Tendsto (fun d : ℝ => (d:ℂ) * (v (θ+σ*(d*x)) - angularOffset s θ d a)⁻¹)
      (𝓝[>] 0) (𝓝 ((E * (z*x - a))⁻¹)) := by
    have hn : z*x - (a:ℂ) ≠ 0 := by
      intro h
      have hi' := congrArg Complex.im h
      simp [hz,hx.ne'] at hi'
    have he : E*z*x - (a:ℂ)*E = E * (z*x - a) := by ring
    have ht := hs.sub_const ((a:ℂ)*E)
    rw [he] at ht
    apply (ht.inv₀ (mul_ne_zero (Complex.exp_ne_zero _) hn)).congr'
    filter_upwards [self_mem_nhdsWithin] with d hd'
    have hd0 : (d:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (show 0 < d from hd').ne'
    have he' : angularOffset s θ d a = v θ + (a:ℂ)*d*E := by
      unfold angularOffset
      rw [circleMap_zero,Complex.ofReal_add,Complex.ofReal_mul,add_mul,← circleMap_zero]
      rw [← radialMomentCurve_eq_circleMap]
    rw [he',show (v (θ+σ*(d*x)) - v θ) / (d:ℂ) - (a:ℂ)*E =
        (v (θ+σ*(d*x)) - (v θ + (a:ℂ)*d*E)) / (d:ℂ) by field_simp; ring,
      inv_div,div_eq_mul_inv]
  have h := (hi 1).sub (hi 2)
  simp only [angularOffsetPair, mul_sub]
  simpa only [angularTangentKernel, Complex.ofReal_one, Complex.ofReal_ofNat,
    mul_inv_rev, div_eq_mul_inv, sub_mul, E, v] using h


variable {g : ℝ → ℂ} {l U C : ℝ} {L : ℝ≥0}

/-- Rescaling a half-period at a one-sided tangent. The sign σ is 1 on
the right and −1 on the left. The slope z uses the increasing variable h. -/
theorem angular_offset_half_limit (hL : LipschitzWith L s) (hp : Function.Periodic s (2*π))
    (hl : 0 < l) (hb : ∀ t, s t ∈ Icc l U) (hd : ∀ᵐ t, DifferentiableAt ℝ s t)
    (hg : Measurable g) (hC : ∀ t, ‖g t‖ ≤ C) (hσ : |σ| = 1) (hz : z.im ≠ 0)
    (hv : Tendsto (fun h : ℝ => (radialMomentCurve s (θ+σ*h) - radialMomentCurve s θ) / (h:ℂ))
      (𝓝[>] 0) (𝓝 (Complex.exp (θ*Complex.I) * z))) {u : ℂ}
    (hu : Tendsto (fun h : ℝ => g (θ+σ*h)) (𝓝[>] 0) (𝓝 u)) :
    Tendsto (fun d : ℝ => ∫ y in 0..π, g (θ+σ*y) * angularOffsetPair s θ d (θ+σ*y))
      (𝓝[>] 0) (𝓝 (u / Complex.exp (θ*Complex.I) * (↑(log 2) / z))) := by
  let E := Complex.exp (θ*Complex.I)
  let F := fun d x : ℝ => g (θ+σ*(d*x)) * ((d:ℂ) * angularOffsetPair s θ d (θ+σ*(d*x)))
  let G := fun d => (Iic (π/d)).indicator (F d)
  have hC0 := (norm_nonneg _).trans (hC 0)
  obtain ⟨B,hB,hb'⟩ := angular_kernel_difference hL hp hl hb hd
  obtain ⟨hint, hbound⟩ := hb' 1 2 (by norm_num) (by norm_num)
  have hm (d : ℝ) : Measurable (G d) := by
    have hcont : Continuous (radialMomentCurve s) := by
      have := hL.continuous
      unfold radialMomentCurve
      fun_prop
    have hparam : Continuous (fun x => θ+σ*(d*x)) := by fun_prop
    apply Measurable.indicator _ measurableSet_Iic
    unfold F angularOffsetPair
    exact (hg.comp hparam.measurable).mul
      (((((hcont.comp hparam).measurable.sub_const _).inv).sub
        (((hcont.comp hparam).measurable.sub_const _).inv)).const_mul _)
  have hlim : Tendsto (fun d => ∫ x in Ioi (0:ℝ), G d x) (𝓝[>] 0)
      (𝓝 (∫ x in Ioi (0:ℝ), u / E * angularTangentKernel z x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x : ℝ => C * (|1-2| * B^2 / (1+x^2)))
      (Eventually.of_forall (fun d => (hm d).aestronglyMeasurable))
      ?_ ((hint.const_mul C).restrict) ?_
    · filter_upwards [self_mem_nhdsWithin] with d hd'
      have hd0 : 0 < d := hd'
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := hx
      by_cases hx' : x ∈ Iic (π/d)
      · rw [show G d x = F d x from indicator_of_mem hx' _]
        have hdx : |d*(σ*x)| ≤ π := by
          rw [abs_mul,abs_mul,hσ,one_mul,abs_of_pos hd0,abs_of_pos hx0,mul_comm]
          exact (le_div_iff₀ hd0).mp hx'
        have hi := hbound θ d (σ*x) hd0 hdx (by positivity) (by positivity)
        rw [show (σ*x)^2 = x^2 by rw [mul_pow,← sq_abs σ,hσ,one_pow,one_mul],
          show d*(σ*x) = σ*(d*x) by ring] at hi
        unfold F
        rw [norm_mul]
        exact mul_le_mul (hC _) hi (norm_nonneg _) hC0
      · rw [show G d x = 0 from indicator_of_notMem hx' _, norm_zero]
        positivity
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := hx
      have hd' : Tendsto (fun d : ℝ => d*x) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
        · simpa only [zero_mul,id_eq] using (tendsto_id.mono_left
            (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0))).mul_const x
        · filter_upwards [self_mem_nhdsWithin] with d hd0
          exact mul_pos hd0 hx0
      have h := (hu.comp hd').mul (angular_offset_pointwise hz hx0 hv)
      rw [show u * (angularTangentKernel z x / Complex.exp (θ*Complex.I)) =
        u / E * angularTangentKernel z x by unfold E; ring] at h
      apply h.congr'
      filter_upwards [self_mem_nhdsWithin,
        (tendsto_nhds_of_tendsto_nhdsWithin hd').eventually (eventually_lt_nhds pi_pos)] with d hd0 hd1
      have hi : x ∈ Iic (π/d) := (le_div_iff₀ (show 0 < d from hd0)).mpr (by rw [mul_comm x d]; exact hd1.le)
      exact (indicator_of_mem hi (F d)).symm
  rw [integral_const_mul, angularTangentKernel_integral_pos hz] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with d hd'
  have hd0 : 0 < d := hd'
  let H := fun y => g (θ+σ*y) * angularOffsetPair s θ d (θ+σ*y)
  have hF (x : ℝ) : F d x = (d:ℂ) * H (d*x) := by unfold F H; ring
  unfold G
  rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic, ← intervalIntegral.integral_of_le
    (div_nonneg pi_pos.le hd0.le)]
  simp_rw [hF]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left H hd0.ne',
    mul_zero,mul_div_cancel₀ _ hd0.ne',Complex.real_smul,Complex.ofReal_inv,
    mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hd0.ne')]

#print axioms angular_offset_half_limit
end Wigner.Oval
end
