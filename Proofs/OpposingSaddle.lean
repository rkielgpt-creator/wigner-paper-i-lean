module
public import OpposingSaddleMoments

@[expose] public section

/-!
Paper I supplement, Lemma 6.2. Stationary phase in the normal form x y.
One partial Fourier transform and inversion at zero give the exact
main term 2π A(0,0)/L and a quantitative L⁻² error.
-/
noncomputable section
namespace Flandrin.OpposingSaddle
open MeasureTheory Real Set FourierTransform
open Flandrin.OpposingCutoff
open scoped ComplexConjugate RealInnerProductSpace SchwartzMap

variable {A : ℝ → 𝓢(ℝ,ℂ)} {M L : ℝ}

def integralXY (A : ℝ → 𝓢(ℝ,ℂ)) (L : ℝ) : ℂ :=
  ∫ x, ∫ y, wave (L*x*y) * A x y

theorem saddle_transform (A : ℝ → 𝓢(ℝ,ℂ)) (hL : 0 < L) :
    integralXY A L = (↑(2*π/L):ℂ) * (∫ w, 𝓕 (A ((-(2*π/L))*w)) w) := by
  let r := -(2*π/L)
  have hr : r ≠ 0 := neg_ne_zero.mpr (by positivity)
  have habs : |r| = 2*π/L := by rw [show r = -(2*π/L) from rfl,abs_neg,abs_of_pos (by positivity)]
  let g (w : ℝ) := 𝓕 (A (r*w)) w
  have hs := Measure.integral_comp_inv_mul_left g r
  rw [Complex.real_smul,habs] at hs
  refine Eq.trans ?_ hs
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change (∫ y, wave (L*x*y) * A x y) = 𝓕 (A (r*(r⁻¹*x))) (r⁻¹*x)
  rw [mul_inv_cancel_left₀ hr,fourier_formula]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  have he : L*x*y = -2*π*(y*(r⁻¹*x)) := by
    unfold r
    field_simp
  simp only [he]

theorem diagonal_measurable (hc : Continuous (fun v : ℝ × ℝ => A v.1 v.2)) (r : ℝ) :
    StronglyMeasurable (fun w => 𝓕 (A (r*w)) w) := by
  have hi : Continuous (fun p : ℝ × ℝ =>
      wave (-2*π*(p.2*p.1)) * A (r*p.1) p.2) :=
    (wave_continuous.comp (by fun_prop)).mul (hc.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd))
  simp only [fourier_formula]
  exact hi.stronglyMeasurable.integral_prod_right'

theorem diagonal_error (hc : Continuous (fun v : ℝ × ℝ => A v.1 v.2))
    (hM : 0 ≤ M) (h : variation A M) (r : ℝ) :
    ‖(∫ w, 𝓕 (A (r*w)) w) - A 0 0‖ ≤ 2 * (M * |r|) * π := by
  have hd := diagonal_measurable hc r
  have hi := (𝓕 (A 0)).integrable (μ := volume)
  have h₁ := integrable_inv_one_add_sq.const_mul (2 * (M * |r|))
  have hb := ae_of_all (volume : Measure ℝ) (diagonal_bound hM h r)
  have h₂ := h₁.mono' (hd.aestronglyMeasurable.sub hi.aestronglyMeasurable) hb
  have h₃ : Integrable (fun w => 𝓕 (A (r*w)) w) := by
    simpa only [sub_add_cancel] using h₂.add hi
  rw [← inversion_zero (A 0),← integral_sub h₃ hi]
  refine (norm_integral_le_of_norm_le h₁ hb).trans ?_
  rw [integral_const_mul,integral_univ_inv_one_add_sq]

theorem saddle_estimate (hc : Continuous (fun v : ℝ × ℝ => A v.1 v.2))
    (hM : 0 ≤ M) (h : variation A M) (hL : 0 < L) :
    ‖integralXY A L - (↑(2*π/L):ℂ) * A 0 0‖ ≤ 2*π*M*(2*π/L)^2 := by
  rw [saddle_transform A hL,← mul_sub,norm_mul,Complex.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (diagonal_error hc hM h (-(2*π/L)))
    (by positivity : 0 ≤ 2*π/L)).trans ?_
  rw [abs_neg,abs_of_pos (by positivity : 0 < 2*π/L)]
  exact le_of_eq (by ring)

#print axioms saddle_transform
#print axioms diagonal_error
#print axioms saddle_estimate
end Flandrin.OpposingSaddle
