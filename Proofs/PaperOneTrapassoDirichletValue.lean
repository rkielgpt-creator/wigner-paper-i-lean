module
public import PaperOneTrapassoDirichletLaplace
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

@[expose] public section

/-!
# Exact Dirichlet sine-integral value, π/2

Independent actual derivation: positive-tail integration by parts gave
existence of the undamped sinc primitive limit and boundedness. The
preceding module computes the genuine Abel-regularized integral using
Fubini. Here a second integration by parts and positive linear change
of variables identify that Abel value with an exponential average of
the actual primitive. Dominated convergence on the explicit sequence
r=1/(n+1) forces the undamped limit to π/2. This is the remaining
scalar limit needed by Trapasso Proposition 3.2. No singular graph
pairing or operator norm claimed.
-/
noncomputable section
namespace Wigner.PaperOneTrapasso
open Real Set MeasureTheory Filter
open scoped Interval Topology

/-- The primitive's genuine derivative, not an abstract antiderivative. -/
theorem sinePrimitive_hasDerivAt_dot (t : ℝ) :
    HasDerivAt sinePrimitiveDot (Real.sinc t) t :=
  intervalIntegral.integral_hasDerivAt_right
    (Real.continuous_sinc.intervalIntegrable 0 t)
    Real.continuous_sinc.aestronglyMeasurable.stronglyMeasurableAtFilter
    Real.continuous_sinc.continuousAt

theorem sinePrimitive_continuous_dot : Continuous sinePrimitiveDot :=
  continuous_iff_continuousAt.mpr fun t => (sinePrimitive_hasDerivAt_dot t).continuousAt

/-- Transfer the genuine damped sinc integral to the primitive by
integration by parts on the half-line, with both boundary terms zero. -/
theorem dampedSinc_primitive_parts_dot {r : ℝ} (hr : 0 < r) :
    (∫ t in Ioi (0:ℝ), Real.exp (-r*t)*Real.sinc t) =
      ∫ t in Ioi (0:ℝ), r*Real.exp (-r*t)*sinePrimitiveDot t := by
  let u : ℝ → ℝ := fun t => Real.exp (-r*t)
  let u' : ℝ → ℝ := fun t => -r*Real.exp (-r*t)
  let μ := (volume : Measure ℝ).restrict (Ioi (0:ℝ))
  have hu : Continuous u := Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hu' : Continuous u' := continuous_const.mul hu
  have hD (t : ℝ) : HasDerivAt u (u' t) t := by
    have he := ((hasDerivAt_id t).const_mul (-r)).exp
    simpa [u,u',mul_comm,Function.comp_def] using he
  have hE : Integrable u μ := integrableOn_exp_mul_Ioi (neg_neg_of_pos hr) 0
  have hInt₁ : IntegrableOn (u * Real.sinc) (Ioi (0:ℝ)) := by
    apply hE.mono' (hu.mul Real.continuous_sinc).aestronglyMeasurable
    filter_upwards with t
    change ‖u t*Real.sinc t‖ ≤ u t
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (Real.abs_sinc_le_one t) (Real.exp_pos _).le
  have hInt₂ : IntegrableOn (u' * sinePrimitiveDot) (Ioi (0:ℝ)) := by
    apply (hE.const_mul (3*r)).mono'
      (hu'.mul sinePrimitive_continuous_dot).aestronglyMeasurable
    filter_upwards with t
    change ‖(-r*u t)*sinePrimitiveDot t‖ ≤ (3*r)*u t
    rw [norm_mul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_neg,abs_of_pos hr,abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ (r*u t)*3 := mul_le_mul_of_nonneg_left (sinePrimitive_abs_le_dot t)
        (mul_nonneg hr.le (Real.exp_pos _).le)
      _ = _ := by ring
  have hc : Continuous (u * sinePrimitiveDot) := hu.mul sinePrimitive_continuous_dot
  have hzero : Tendsto (u * sinePrimitiveDot) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h : Tendsto (u * sinePrimitiveDot) (𝓝 (0:ℝ))
        (𝓝 ((u*sinePrimitiveDot) 0)) := hc.continuousAt
    have h0 : (u * sinePrimitiveDot) 0 = 0 := by simp [sinePrimitiveDot]
    rw [h0] at h
    exact h.mono_left nhdsWithin_le_nhds
  have huInf : Tendsto u atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_const_nhds.neg_mul_atTop (neg_neg_of_pos hr) tendsto_id)
  have hinfty : Tendsto (u * sinePrimitiveDot) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (g := fun t : ℝ => 3*u t) (fun _ => norm_nonneg _) (fun t => ?_) ?_
    · change ‖u t*sinePrimitiveDot t‖ ≤ 3*u t
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      calc
        _ ≤ u t*3 := mul_le_mul_of_nonneg_left (sinePrimitive_abs_le_dot t) (Real.exp_pos _).le
        _ = _ := mul_comm _ _
    · simpa only [mul_zero] using huInf.const_mul 3
  have hParts := integral_Ioi_mul_deriv_eq_deriv_mul
    (fun t _ => hD t) (fun t _ => sinePrimitive_hasDerivAt_dot t) hInt₁ hInt₂ hzero hinfty
  change (∫ t in Ioi (0:ℝ), u t*Real.sinc t) =
    0-0-∫ t in Ioi (0:ℝ), u' t*sinePrimitiveDot t at hParts
  change (∫ t in Ioi (0:ℝ), u t*Real.sinc t) =
    ∫ t in Ioi (0:ℝ), r*u t*sinePrimitiveDot t
  rw [hParts]
  simp only [sub_self,zero_sub,u',u,neg_mul,integral_neg,neg_neg]

/-- Exact positive scaling: the Abel value is the exponential average
of the primitive at t/r, with no freely chosen dominating constant. -/
theorem dampedSinc_scaled_primitive_dot {r : ℝ} (hr : 0 < r) :
    (∫ t in Ioi (0:ℝ), Real.exp (-r*t)*Real.sinc t) =
      ∫ x in Ioi (0:ℝ), Real.exp (-x)*sinePrimitiveDot (x/r) := by
  rw [dampedSinc_primitive_parts_dot hr]
  let g : ℝ → ℝ := fun x => Real.exp (-x)*sinePrimitiveDot (x/r)
  have hg (t : ℝ) : r*Real.exp (-r*t)*sinePrimitiveDot t = r*g (r*t) := by
    unfold g
    rw [mul_div_cancel_left₀ t hr.ne',neg_mul]
    ring
  simp_rw [hg]
  rw [integral_const_mul]
  have he := integral_comp_mul_left_Ioi' g (0:ℝ) hr
  simpa only [smul_eq_mul,mul_zero,g] using he

/-- Exact Dirichlet value of the undamped sine-integral primitive. -/
theorem sinePrimitive_tendsto_pi_div_two_dot :
    Tendsto sinePrimitiveDot atTop (𝓝 (Real.pi/2)) := by
  obtain ⟨L,hL⟩ := sinePrimitive_tendsto_exists_dot
  let μ := (volume : Measure ℝ).restrict (Ioi (0:ℝ))
  let F (n : ℕ) (x : ℝ) := Real.exp (-x)*sinePrimitiveDot ((n+1:ℝ)*x)
  let g (x : ℝ) := Real.exp (-x)*L
  have hNat : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hD : Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => 3*Real.exp (-x))
    · intro n
      have hc : Continuous (F n) := by
        unfold F
        exact (Real.continuous_exp.comp continuous_neg).mul
          (sinePrimitive_continuous_dot.comp (continuous_const.mul continuous_id))
      exact hc.aestronglyMeasurable
    · exact (integrableOn_exp_neg_Ioi (0:ℝ)).const_mul 3
    · intro n
      filter_upwards with x
      unfold F
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      calc
        _ ≤ Real.exp (-x)*3 := mul_le_mul_of_nonneg_left
          (sinePrimitive_abs_le_dot _) (Real.exp_pos _).le
        _ = _ := mul_comm _ _
    · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with x hx
      have hx0 : 0 < x := hx
      have hh := hL.comp (hNat.atTop_mul_const hx0)
      exact hh.const_mul (Real.exp (-x))
  have hg : (∫ x, g x ∂μ) = L := by
    unfold g μ
    rw [integral_mul_const,integral_exp_neg_Ioi_zero,one_mul]
  rw [hg] at hD
  have hAr (n : ℕ) : (∫ x, F n x ∂μ) = Real.arctan ((n:ℝ)+1) := by
    let r : ℝ := ((n:ℝ)+1)⁻¹
    have hr : 0 < r := by dsimp [r];positivity
    have he := (dampedSinc_scaled_primitive_dot hr).symm.trans (dampedSinc_arctan_dot hr)
    have hr' : r = ((n:ℝ)+1)⁻¹ := rfl
    rw [hr'] at he
    simpa only [F,μ,div_inv_eq_mul,mul_comm,one_div,mul_one,one_mul,inv_inv] using he
  have hA : Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (Real.pi/2)) := by
    have ht := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hNat
    simpa only [Function.comp_def,← hAr] using ht
  have hEq : L = Real.pi/2 := tendsto_nhds_unique hD hA
  rwa [hEq] at hL

#print axioms sinePrimitive_hasDerivAt_dot
#print axioms sinePrimitive_continuous_dot
#print axioms dampedSinc_primitive_parts_dot
#print axioms dampedSinc_scaled_primitive_dot
#print axioms sinePrimitive_tendsto_pi_div_two_dot
end Wigner.PaperOneTrapasso
