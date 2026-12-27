module
public import ShearKernelGrowth
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

@[expose] public section

/-! Absolute convergence of the scalar majorant for the damped inversion
integral. Splitting the determinant gain between both Cauchy factors
gives a product of integrable functions even in dimension one. -/

noncomputable section
namespace Flandrin.Shear
open Complex MeasureTheory
open scoped Real ComplexConjugate

variable {b σ ε c r : ℝ} {d : ℕ}

theorem dampFreq_ne_zero (hσ : 0 < σ) (x : ℝ) : dampFreq σ x ≠ 0 :=
  s_ne_zero (by simpa)

private theorem inv_comparison {x y c : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x ≤ c * y) :
    y⁻¹ ≤ c * x⁻¹ := by
  rw [← div_eq_mul_inv,le_div_iff₀ hx,inv_mul_eq_div,div_le_iff₀ hy]
  exact h

private theorem cauchy_comparison (hσ : 0 < σ) (x : ℝ) :
    ‖dampFreq σ x‖⁻¹ ≤ (σ⁻¹+1) * (1+|x|)⁻¹ := by
  apply inv_comparison (by positivity) (norm_pos_iff.mpr (dampFreq_ne_zero hσ x))
  have h₁ := abs_re_le_norm (dampFreq σ x)
  have h₂ := abs_im_le_norm (dampFreq σ x)
  rw [dampFreq_re,abs_of_pos hσ] at h₁
  rw [dampFreq_im] at h₂
  rw [add_mul,one_mul]
  apply add_le_add _ h₂
  rw [inv_mul_eq_div,le_div_iff₀ hσ,one_mul]
  exact h₁

private theorem cauchy_share (hd : 1 ≤ d) (hσ : 0 < σ) (hc : 0 < c) (hr : 0 < r)
    (x : ℝ) (hx : 1+|x| ≤ c*r) :
    ‖dampFreq σ x‖⁻¹ * (r⁻¹)^((d:ℝ)/4) ≤
      ((σ⁻¹+1) * c^((d:ℝ)/4)) * (1+|x|)^(-(5/4:ℝ)) := by
  have hr' := inv_comparison (by positivity) hr hx
  have hp : (r⁻¹)^((d:ℝ)/4) ≤ c^((d:ℝ)/4) * (1+|x|)^(-(1/4:ℝ)) := by
    refine (Real.rpow_le_rpow (by positivity) hr' (by positivity : 0 ≤ (d:ℝ)/4)).trans ?_
    rw [Real.mul_rpow hc.le (by positivity),Real.inv_rpow (by positivity),
      ← Real.rpow_neg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.rpow_le_rpow_of_exponent_le (by simp)
    have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  refine (mul_le_mul (cauchy_comparison hσ x) hp (by positivity) (by positivity)).trans_eq ?_
  rw [show -(5/4:ℝ) = -1 + -(1/4:ℝ) by norm_num,Real.rpow_add (by positivity),
    Real.rpow_neg_one]
  ring

theorem cauchy_norm_integrable (hd : 1 ≤ d) (hb : 0 < b) (hσ : 0 < σ) (hε : 0 < ε) :
    Integrable (fun p : ℝ × ℝ =>
      (‖dampFreq (σ/2) p.1‖ * ‖dampFreq (σ/2) p.2‖)⁻¹ *
      (D b (dampFreq σ (p.1+p.2)) (ε*(p.1-p.2)) + 2*√b*σ)⁻¹ ^ ((d:ℝ)/2)) := by
  obtain ⟨c,hc,h⟩ := D_growth hb hσ hε
  let f : ℝ → ℝ := fun x =>
    (((σ/2)⁻¹+1) * c^((d:ℝ)/4)) * (1+|x|)^(-(5/4:ℝ))
  have hf : Integrable f := by
    have h₀ : Integrable (fun x : ℝ => (1+‖x‖)^(-(5/4:ℝ))) :=
      integrable_one_add_norm (by norm_num)
    simpa only [Real.norm_eq_abs] using h₀.const_mul (((σ/2)⁻¹+1) * c^((d:ℝ)/4))
  apply (hf.mul_prod hf).mono'
  · apply Measurable.aestronglyMeasurable
    unfold D dampFreq
    fun_prop
  refine ae_of_all _ fun ⟨x,y⟩ => ?_
  let r := D b (dampFreq σ (x+y)) (ε*(x-y)) + 2*√b*σ
  have hr : 0 < r := add_pos (D_pos hb (by simpa) _) (by positivity)
  have hx : 1+|x| ≤ c*r := (le_add_of_nonneg_right (abs_nonneg y)).trans (h x y)
  have hy : 1+|y| ≤ c*r := by linarith [show 1+|x|+|y| ≤ c*r from h x y,abs_nonneg x]
  have hσ' : 0 < σ/2 := by positivity
  change ‖(‖dampFreq (σ/2) x‖ * ‖dampFreq (σ/2) y‖)⁻¹ * r⁻¹ ^ ((d:ℝ)/2)‖ ≤ f x * f y
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),mul_inv,
    show (d:ℝ)/2 = d/4 + d/4 by ring,Real.rpow_add (by positivity),mul_mul_mul_comm]
  exact mul_le_mul (cauchy_share hd hσ' hc hr x hx) (cauchy_share hd hσ' hc hr y hy)
    (by positivity) (by unfold f; positivity)

theorem cauchy_inverse_integrable (hd : 1 ≤ d) (hb : 0 < b) (hσ : 0 < σ) (hε : 0 < ε) :
    Integrable (fun p : ℝ × ℝ =>
      (‖dampFreq (σ/2) p.1‖ * ‖dampFreq (σ/2) p.2‖)⁻¹ *
      (D b (dampFreq σ (p.1+p.2)) (ε*(p.1-p.2)) + 2*√b*σ) ^ (-(d:ℝ)/2)) := by
  refine (cauchy_norm_integrable hd hb hσ hε).congr (ae_of_all _ fun p => ?_)
  have h : 0 < D b (dampFreq σ (p.1+p.2)) (ε*(p.1-p.2)) :=
    D_pos hb (by simpa) _
  dsimp only
  rw [Real.inv_rpow (by positivity),neg_div,Real.rpow_neg (by positivity)]

#print axioms cauchy_norm_integrable
#print axioms cauchy_inverse_integrable
end Flandrin.Shear
