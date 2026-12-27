module
public import OpposingLowZonalKernel

@[expose] public section

/-! The radial factor taking Lebesgue energy inputs on the line to
r³ dr. The area of S³ is kept separate here. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open Real Set MeasureTheory Wigner.Opposing.Tube Flandrin.OpposingShell
open scoped ContDiff Interval Topology ENNReal

def radialValue (f : ℝ → ℂ) (r : ℝ) := f (r^2) / ((Real.pi*r:ℝ):ℂ)

theorem radial_square (f : ℝ → ℂ) {r : ℝ} (hr : 0 < r) :
    r^3 * ‖radialValue f r‖^2 =
      (2*Real.pi^2)⁻¹ * (2*r*‖f (r^2)‖^2) := by
  rw [radialValue,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  field_simp

theorem radial_sq_integrable {f : ℝ → ℂ} (hf : MemLp f 2) :
    Integrable (fun r : Ioi (0:ℝ) => ‖radialValue f r‖^2) (.volumeIoiPow 3) := by
  have hi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hd (r : ℝ) (_ : r ∈ Ioi (0:ℝ)) :
      HasDerivWithinAt (fun t : ℝ => t^2) (2*r) (Ioi 0) r := by
    simpa using ((hasDerivAt_id' r).fun_pow 2).hasDerivWithinAt (s:=Ioi 0)
  have hin : InjOn (fun r : ℝ => r^2) (Ioi 0) := by
    intro r hr t ht he
    exact (sq_eq_sq₀ (le_of_lt hr) (le_of_lt ht)).mp he
  have hx := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    hd hin _).mp hi.integrableOn
  have hy : IntegrableOn (fun r : ℝ => r^3 * ‖radialValue f r‖^2) (Ioi 0) := by
    refine IntegrableOn.congr_fun (hx.const_mul ((2*Real.pi^2)⁻¹)) ?_ measurableSet_Ioi
    intro r hr
    have h := mem_Ioi.mp hr
    dsimp only
    rw [radial_square f h,abs_of_pos (by positivity),smul_eq_mul]
  rw [integrableOn_iff_comap_subtypeVal measurableSet_Ioi] at hy
  rw [Measure.volumeIoiPow,integrable_withDensity_iff_integrable_smul'
    (by fun_prop) (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  apply hy.congr
  filter_upwards with r
  simp only [Function.comp_apply,ENNReal.toReal_ofReal (pow_nonneg (mem_Ioi.mp r.property).le _),
    smul_eq_mul]

theorem radial_sq_integral (f : ℝ → ℂ) :
    (∫ r : Ioi (0:ℝ), ‖radialValue f r‖^2 ∂(.volumeIoiPow 3)) =
      (2*Real.pi^2)⁻¹ * ∫ u in Ioi (0:ℝ), ‖f u‖^2 := by
  have hh := integral_comp_rpow_Ioi_of_pos (g:=fun u : ℝ => ‖f u‖^2) (p:=2) (by norm_num)
  simp only [show (2:ℝ)-1=1 by norm_num,Real.rpow_one,Real.rpow_two,smul_eq_mul] at hh
  rw [← hh,← integral_const_mul]
  simp only [Measure.volumeIoiPow,ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul ((measurable_subtypeVal.pow_const _).real_toNNReal)]
  rw [integral_subtype_comap measurableSet_Ioi
    (fun r : ℝ => Real.toNNReal (r^3) • ‖radialValue f r‖^2)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  dsimp only
  rw [NNReal.smul_def,Real.coe_toNNReal _ (pow_nonneg (mem_Ioi.mp hr).le _),smul_eq_mul,
    radial_square f (mem_Ioi.mp hr)]

end Flandrin.OpposingTemporal.Stationary.Low
