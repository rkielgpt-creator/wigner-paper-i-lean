module
public import OpposingCutoffMultiplier
public import OpposingCutoffDerivative
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
Paper I supplement, Lemma 6.2. In the normalized saddle chart take a
partial Fourier transform in the second variable. Three derivatives
in that variable make the first Fourier moment integrable on the line.
-/
noncomputable section
namespace Flandrin.OpposingSaddle
open MeasureTheory Real Set FourierTransform LineDeriv
open Flandrin.OpposingCutoff
open scoped ComplexConjugate RealInnerProductSpace SchwartzMap

def third (f : 𝓢(ℝ,ℂ)) := moment 1 (moment 1 (moment 1 f))

theorem third_fourier (f : 𝓢(ℝ,ℂ)) (w : ℝ) :
    𝓕 (third f) w = (w:ℂ)^3 * 𝓕 f w := by
  simp only [third,moment_fourier,Real.inner_apply,mul_one]
  ring

theorem third_vanish {f : 𝓢(ℝ,ℂ)} {S : Set ℝ} (hs : IsClosed S) (h : ∀ y ∉ S, f y = 0)
    {y : ℝ} (hy : y ∉ S) : third f y = 0 := by
  have he : ⇑f =ᶠ[nhds y] (fun _ => (0:ℂ)) := by
    filter_upwards [hs.isOpen_compl.mem_nhds hy] with x hx
    exact h x hx
  exact (moment_local_zero (moment_local_zero (moment_local_zero he 1) 1) 1).eq_of_nhds

theorem fourier_formula (f : 𝓢(ℝ,ℂ)) (w : ℝ) :
    𝓕 f w = ∫ y, wave (-2*π*(y*w)) * f y := by
  rw [SchwartzMap.fourier_coe,Real.fourier_eq']
  simp only [smul_eq_mul,wave,Real.inner_apply]

theorem fourier_sub_bound (f g : 𝓢(ℝ,ℂ)) (w : ℝ) :
    ‖𝓕 f w - 𝓕 g w‖ ≤ ∫ y, ‖f y - g y‖ := by
  rw [← sub_apply, ← fourier_sub,fourier_formula]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul,norm_wave,one_mul,sub_apply,le_refl]

theorem inversion_zero (f : 𝓢(ℝ,ℂ)) : (∫ y, 𝓕 f y) = f 0 := by
  have he := congrArg (fun g : 𝓢(ℝ,ℂ) => g 0) (fourierInv_fourier_eq (F:=𝓢(ℝ,ℂ)) f)
  simpa only [SchwartzMap.fourierInv_coe,Real.fourierInv_eq',Real.inner_apply,
    mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_smul] using he

theorem decay_algebra {X B w : ℝ} (hX : 0 ≤ X) (hB : 0 ≤ B)
    (h₀ : X ≤ B * |w|) (h₃ : |w|^3 * X ≤ B * |w|) :
    X ≤ 2 * B * (1+w^2)⁻¹ := by
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have he : X ≤ B ∧ w^2 * X ≤ B := by
    rcases le_or_gt |w| 1 with h | h
    · have h₁ := h₀.trans (mul_le_of_le_one_right hB h)
      have h₂ : w^2 ≤ 1 := by
        rw [← sq_abs]
        nlinarith only [h,abs_nonneg w]
      exact ⟨h₁,(mul_le_of_le_one_left hX h₂).trans h₁⟩
    · have h₂ : w^2 * X ≤ B := by
        apply le_of_mul_le_mul_right _ (lt_trans zero_lt_one h)
        rw [← sq_abs]
        linarith only [h₃]
      have h₁ : 1 ≤ w^2 := by
        rw [← sq_abs]
        exact one_le_pow₀ h.le
      exact ⟨(le_mul_of_one_le_left hX h₁).trans h₂,h₂⟩
  linarith only [he.1,he.2]

variable {A : ℝ → 𝓢(ℝ,ℂ)} {M : ℝ}

/-- Integrated Lipschitz bounds for the original and differentiated slices. -/
def variation (A : ℝ → 𝓢(ℝ,ℂ)) (M : ℝ) : Prop :=
  ∀ x, (∫ y, ‖A x y - A 0 y‖) ≤ M * |x| ∧
    (∫ y, ‖third (A x) y - third (A 0) y‖) ≤ M * |x|

theorem diagonal_bound (hM : 0 ≤ M) (h : variation A M) (r w : ℝ) :
    ‖𝓕 (A (r*w)) w - 𝓕 (A 0) w‖ ≤ 2 * (M * |r|) * (1+w^2)⁻¹ := by
  obtain ⟨h₀,h₃⟩ := h (r*w)
  rw [abs_mul,← mul_assoc] at h₀ h₃
  refine decay_algebra (norm_nonneg _) (by positivity) ((fourier_sub_bound _ _ _).trans h₀) ?_
  have hh := (fourier_sub_bound _ _ w).trans h₃
  rw [third_fourier,third_fourier,← mul_sub,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_eq_abs] at hh
  exact hh

#print axioms third_fourier
#print axioms diagonal_bound
end Flandrin.OpposingSaddle
