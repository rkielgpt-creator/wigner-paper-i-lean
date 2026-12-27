module
public import OpposingExtIdentityAstra

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube.Ext
open Real Set MeasureTheory Flandrin.OpposingCutoff.Small Flandrin.OpposingShell
open Flandrin.OpposingTemporal.Stationary.Low (shear_pos)
open scoped Real ContDiff

variable {e L l c M q u : ℝ} {j : ℕ} {χ : ℝ → ℝ}

/-- Transfer the integrated temporal estimate to the original Cartesian kernel,
including both copies of the scale Jacobian. -/
theorem Scale.integral_bound {D : ℝ} (s : Scale e L l c M q) (hD : 0 ≤ D)
    (hχ : ContDiff ℝ ∞ χ) (X Y : Four)
    (h : (M*q)⁻¹ ≤ 4*c → ∀ u : ℝ, |u| ≤ 4*c →
      ‖∫ z in band, temporal e M l c q u j χ X Y z‖ ≤ D) :
    ‖∫ p, exteriorKernel e M q j χ (mask e L l c M q) X Y p‖ ≤ D := by
  rw [chart_integral (shear_pos e) s.time]
  let F := pulled e L l c M q j χ X Y
  change q^2*‖∫ p, F p‖ ≤ D
  have hq := s.time
  by_cases ha : (M*q)⁻¹ ≤ 4*c
  swap
  · have he : F = 0 := by
      ext1 p
      exact by_contra fun hn => ha (s.pulled_support (z:=p.1) (u:=p.2) hn).2.2
    simpa only [he,Pi.zero_apply,integral_zero,norm_zero,mul_zero] using hD
  let U := Icc (-(4*c)) (4*c)
  let G := fun p : ℝ × ℝ => (((q:ℂ)^2)⁻¹ * outer L M q p.2) * temporal e M l c q p.2 j χ X Y p.1
  have hv : ∀ p ∉ band ×ˢ U, F p = 0 := by
    intro p hp
    by_contra hn
    obtain ⟨hz,hu,_⟩ := s.pulled_support (z:=p.1) (u:=p.2) hn
    exact hp ⟨⟨by linarith only [hz.1],by linarith only [hz.2]⟩,abs_le.mp hu⟩
  have he : (∫ p, F p) = ∫ p in band ×ˢ U, G p := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hv]
    refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) ?_
    intro p hp
    exact s.pulled_eq ha (abs_le.mpr hp.2) _ _ _ _ p.1
  have hg : Continuous G := by
    have ho : Continuous (fun p : ℝ × ℝ => outer L M q p.2) := by
      have hc := retained_cut_smooth.continuous
      unfold outer
      fun_prop
    exact (continuous_const.mul (Complex.continuous_ofReal.comp ho)).mul
      (temporal_continuous hχ e M l c q j X Y)
  have hi : IntegrableOn G (band ×ˢ U) volume := hg.continuousOn.integrableOn_compact
    (show IsCompact (band ×ˢ U) from isCompact_Icc.prod isCompact_Icc)
  rw [he,Measure.volume_eq_prod,← Measure.prod_restrict]
  rw [IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict] at hi
  rw [integral_prod_symm _ hi]
  have h₀ (u : ℝ) (hu : u ∈ U) : ‖∫ z in band, G (z,u)‖ ≤ (q^2)⁻¹*D := by
    dsimp only [G]
    rw [integral_const_mul,norm_mul,norm_mul,norm_inv,norm_pow,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hq,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (outer_unit L M q u).1]
    exact mul_le_mul (mul_le_of_le_one_right (by positivity) (outer_unit L M q u).2)
      (h ha u (abs_le.mpr hu)) (norm_nonneg _) (by positivity)
  have hc := s.small
  have hb := Wide.interval_outer (x:=-(4*c)) (y:=4*c) (by linarith) h₀
  refine (mul_le_mul_of_nonneg_left hb (sq_nonneg q)).trans ?_
  rw [← mul_assoc,← mul_assoc,mul_inv_cancel₀ (by positivity : q^2 ≠ 0),one_mul]
  exact mul_le_of_le_one_right hD (by linarith only [s.cap])

#print axioms Scale.integral_bound
end Wigner.Opposing.Tube.Ext
