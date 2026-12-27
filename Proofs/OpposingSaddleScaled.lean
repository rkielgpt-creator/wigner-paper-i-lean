module
public import OpposingSaddle

@[expose] public section

/-!
Paper I supplement, Lemma 6.2. Convert ordinary derivative bounds on a
fixed compact transverse interval to the integrated hypotheses, and
restore the p⁻² Jacobian and L/p² frequency of the saddle chart.
-/
noncomputable section
namespace Flandrin.OpposingSaddle
open MeasureTheory Real Set FourierTransform
open Flandrin.OpposingCutoff
open scoped ComplexConjugate RealInnerProductSpace SchwartzMap

variable {A : ℝ → 𝓢(ℝ,ℂ)} {a b C p L : ℝ}

def horizontal (A : ℝ → 𝓢(ℝ,ℂ)) (C : ℝ) : Prop :=
  ∀ y, Differentiable ℝ (fun x => A x y) ∧ ∀ x, ‖deriv (fun z => A z y) x‖ ≤ C

theorem integrated_horizontal (hab : a ≤ b) (hk : ∀ x y, y ∉ Icc a b → A x y = 0)
    (h : horizontal A C) (x : ℝ) :
    (∫ y, ‖A x y - A 0 y‖) ≤ ((b-a)*C) * |x| := by
  have hz (y : ℝ) (hy : y ∉ Icc a b) : ‖A x y - A 0 y‖ = 0 := by
    rw [hk x y hy,hk 0 y hy,sub_self,norm_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  have hi : IntegrableOn (fun y => ‖A x y - A 0 y‖) (Icc a b) :=
    ((A x).integrable.sub (A 0).integrable).norm.integrableOn
  have hj : IntegrableOn (fun _ => C * |x|) (Icc a b) := integrableOn_const (by simp)
  refine (setIntegral_mono_on hi hj measurableSet_Icc ?_).trans ?_
  · intro y _
    obtain ⟨hd,hc⟩ := h y
    have he := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun z _ => hd z) (fun z _ => hc z) (convex_univ : Convex ℝ (univ : Set ℝ))
      (mem_univ (0:ℝ)) (mem_univ x)
    simpa only [sub_zero,Real.norm_eq_abs] using he
  · rw [setIntegral_const,Real.volume_real_Icc_of_le hab,smul_eq_mul,mul_assoc]

theorem compact_variation (hab : a ≤ b) (hk : ∀ x y, y ∉ Icc a b → A x y = 0)
    (h : horizontal A C) (h₃ : horizontal (fun x => third (A x)) C) :
    variation A ((b-a)*C) := by
  intro x
  exact ⟨integrated_horizontal hab hk h x,integrated_horizontal hab
    (fun x y hy => third_vanish isClosed_Icc (hk x) hy) h₃ x⟩

theorem scaled_saddle (hc : Continuous (fun v : ℝ × ℝ => A v.1 v.2))
    (hab : a ≤ b) (hk : ∀ x y, y ∉ Icc a b → A x y = 0)
    (hC : 0 ≤ C) (h : horizontal A C) (h₃ : horizontal (fun x => third (A x)) C)
    (hp : 0 < p) (hL : 0 < L) :
    ‖(↑((p^2)⁻¹) : ℂ) * integralXY A (L/p^2) - (↑(2*π/L):ℂ) * A 0 0‖ ≤
      (2*π*((b-a)*C)*(2*π)^2) * (p^2/L^2) := by
  have he := saddle_estimate hc (mul_nonneg (sub_nonneg.mpr hab) hC)
    (compact_variation hab hk h h₃) (show 0 < L/p^2 by positivity)
  have eq : (↑(2*π/L):ℂ) = Complex.ofReal ((p^2)⁻¹) * Complex.ofReal (2*π/(L/p^2)) := by
    rw [← Complex.ofReal_mul]
    congr 1
    field_simp
  rw [eq,mul_assoc,← mul_sub,norm_mul,Complex.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (p^2)⁻¹)).trans ?_
  exact le_of_eq (by field_simp)

#print axioms compact_variation
#print axioms scaled_saddle
end Flandrin.OpposingSaddle
