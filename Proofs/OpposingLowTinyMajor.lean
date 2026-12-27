module
public import OpposingLowTinyGaussian

@[expose] public section

/-! The two square roots in the radial density supply a full
power of the width for each energy interval after Cauchy–Schwarz. -/
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin.OpposingShell
open scoped Real

def tinyWeight (H : ℝ) := (Icc 0 H).indicator (fun _ => √H)

def tinyMajor (H : ℝ) (f : Data ℝ) (u : ℝ) := tinyWeight H u * ‖f u‖

theorem tinyWeight_nonneg (H u : ℝ) : 0 ≤ tinyWeight H u :=
  indicator_nonneg (fun _ _ => Real.sqrt_nonneg _) _

theorem tinyMajor_nonneg (H : ℝ) (f : Data ℝ) (u : ℝ) : 0 ≤ tinyMajor H f u :=
  mul_nonneg (tinyWeight_nonneg H u) (norm_nonneg _)

theorem tinyMajor_le {H u : ℝ} (f : Data ℝ) (hu : u ∈ Icc (0:ℝ) H) :
    √u * ‖f u‖ ≤ tinyMajor H f u := by
  rw [tinyMajor,tinyWeight,indicator_of_mem hu]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hu.2) (norm_nonneg _)

theorem tinyMajor_integral {H : ℝ} (hH : 0 ≤ H) (f : Data ℝ) :
    Integrable (tinyMajor H f) ∧ (∫ u, tinyMajor H f u) ≤ H * ‖f‖ := by
  have hw : MemLp (tinyWeight H) 2 volume :=
    memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet _
      (Or.inr isCompact_Icc.measure_lt_top.ne)
  have hf := (Lp.memLp f).norm
  have he : (fun u => tinyWeight H u ^ 2) = (Icc 0 H).indicator (fun _ => H) := by
    funext u
    by_cases h : u ∈ Icc 0 H <;> simp [tinyWeight,h,Real.sq_sqrt hH]
  have hs : (∫ u, tinyWeight H u ^ 2) = H^2 := by
    rw [he,integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul,
      Real.volume_real_Icc_of_le hH,sub_zero,sq]
  refine ⟨hw.integrable_mul hf,?_⟩
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=volume)
    (f:=tinyWeight H) (g:=fun x => ‖f x‖) Real.HolderConjugate.two_two
    (ae_of_all _ (tinyWeight_nonneg H)) (ae_of_all _ fun x => norm_nonneg _)
    (by simpa using hw) (by simpa using hf)
  simpa only [tinyMajor,Real.rpow_two,← Real.sqrt_eq_rpow,hs,← space_sq,Real.sqrt_sq hH,
    Real.sqrt_sq (norm_nonneg f)] using hh

theorem tinyMajor_pair {H C : ℝ} (hH : 0 ≤ H) (hC : 0 ≤ C) (f : Data ℝ)
    {g : ℝ → ℂ} (h : ∀ᵐ u ∂volume, 0 < u → ‖g u‖ ≤ C * tinyMajor H f u) :
    ‖∫ u in Ioi (0:ℝ), g u‖ ≤ C * (H * ‖f‖) := by
  obtain ⟨hi,hb⟩ := tinyMajor_integral hH f
  refine (norm_integral_le_of_norm_le ((hi.const_mul C).integrableOn (s:=Ioi (0:ℝ))) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae h] with u hu hv
    exact hv hu
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ hb) hC
  exact setIntegral_le_integral hi (ae_of_all _ (tinyMajor_nonneg H f))

end Wigner.Opposing.Tube
