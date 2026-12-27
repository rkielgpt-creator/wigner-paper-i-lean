module
public import ShearVacuumNormalized
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
@[expose] public section
/-! Scalar Fourier estimate for the two separated-band subtraction terms. -/
noncomputable section
namespace Wigner.SupplementPV
open MeasureTheory Complex Set Filter
open scoped Topology ContDiff

def bumpIntegral (ψ : ℝ → ℂ) (z : ℝ) := ∫ t, ψ t * shiftCharacterDot z t
def Window (ψ : ℝ → ℂ) : Prop := ∀ t ∉ Icc (-2:ℝ) 2, ψ t = 0
variable {ψ : ℝ → ℂ} {P : ℝ}

theorem Window.derivative (h : Window ψ) : Window (deriv ψ) := by
  intro t ht
  have he : ψ =ᶠ[𝓝 t] (fun _ => 0) := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht] with x hx
    exact h x hx
  rw [he.deriv_eq]; simp

theorem Window.int_mul (h : Window ψ) (hc : Continuous ψ) {f : ℝ → ℂ}
    (hf : Continuous f) : Integrable (ψ*f) volume := by
  apply (hc.mul hf).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=(-2:ℝ)) (b:=2))
  intro t ht
  exact by_contra fun hx => ht (by simp [h t hx])

theorem char_hasDeriv (z t : ℝ) : HasDerivAt (shiftCharacterDot z)
    (((z:ℂ)*I)*shiftCharacterDot z t) t := by
  have h := (((hasDerivAt_id' t).const_mul z).ofReal_comp.mul_const I).cexp
  simpa only [shiftCharacterDot,mul_one,Function.comp_def,mul_comm (exp _)] using! h

theorem bump_parts (h : Window ψ) (hs : ContDiff ℝ ∞ ψ) (z : ℝ) :
    (z:ℂ)*I*bumpIntegral ψ z = -bumpIntegral (deriv ψ) z := by
  have hc : Continuous (shiftCharacterDot z) := continuous_iff_continuousAt.mpr
    fun t => (char_hasDeriv z t).continuousAt
  have h0 : Tendsto (ψ * shiftCharacterDot z) atBot (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_lt_atBot (-2:ℝ)] with t ht
    simp [h t (fun hx => ht.not_ge hx.1)]
  have h1 : Tendsto (ψ * shiftCharacterDot z) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (2:ℝ)] with t ht
    simp [h t (fun hx => ht.not_ge hx.2)]
  let D := fun t => (z:ℂ)*I*shiftCharacterDot z t
  have hi := integral_mul_deriv_eq_deriv_mul
    (u:=ψ) (v:=shiftCharacterDot z) (u':=deriv ψ) (v':=D)
    (fun t _ => (hs.differentiable (by simp) t).hasDerivAt) (fun t _ => char_hasDeriv z t)
    (h.int_mul hs.continuous (continuous_const.mul hc))
    (h.derivative.int_mul (hs.continuous_deriv (by simp)) hc) h0 h1
  simpa only [D,mul_left_comm (ψ _),integral_const_mul,sub_zero,zero_sub,bumpIntegral] using hi

theorem window_bound (hf : ∀ t, ‖ψ t‖ ≤ P) (h : Window ψ) :
    ‖∫ t, ψ t‖ ≤ 4*P := by
  let B := Icc (-2:ℝ) 2
  have hi : Integrable (B.indicator (fun _ => P)) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)
  have hm : ∀ᵐ t ∂volume, ‖ψ t‖ ≤ B.indicator (fun _ => P) t := by
    filter_upwards with t
    by_cases ht : t ∈ B
    · rw [indicator_of_mem ht]; exact hf t
    · rw [h t ht,norm_zero,indicator_of_notMem ht]
  refine (norm_integral_le_of_norm_le hi hm).trans ?_
  rw [integral_indicator measurableSet_Icc,setIntegral_const,Measure.real,Real.volume_Icc]
  norm_num [B,smul_eq_mul]

#print axioms bump_parts
end Wigner.SupplementPV
