module
public import ShearKernel

@[expose] public section

/-! Growth of the norm denominator at fixed positive damping. The
second square controls the shear frequency, and the first square then
controls the remaining frequency. -/

noncomputable section
namespace Flandrin.Shear
open Complex MeasureTheory
open scoped Real ComplexConjugate

def dampFreq (σ τ : ℝ) : ℂ := σ + τ * I

@[simp] theorem dampFreq_re (σ τ : ℝ) : (dampFreq σ τ).re = σ := by simp [dampFreq]
@[simp] theorem dampFreq_im (σ τ : ℝ) : (dampFreq σ τ).im = τ := by simp [dampFreq]

variable {b σ ε : ℝ}

theorem D_t (hb : 0 < b) (hσ : 0 < σ) (τ t : ℝ) :
    √b * σ * |t| ≤ D b (dampFreq σ τ) t := by
  have hd := D_pos hb (show 0 < (dampFreq σ τ).re by simpa) t
  apply (sq_le_sq₀ (by positivity) hd.le).mp
  rw [D_sq hb,dampFreq_re,mul_pow,mul_pow,Real.sq_sqrt hb.le,sq_abs]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem D_τ (hb : 0 < b) (hσ : 0 < σ) (τ t : ℝ) :
    √b * |τ| ≤ D b (dampFreq σ τ) t + 1 + |t|/2 := by
  have hd := D_pos hb (show 0 < (dampFreq σ τ).re by simpa) t
  have hl : 1-t^2/4+b*normSq (dampFreq σ τ) ≤ D b (dampFreq σ τ) t := by
    refine (le_abs_self _).trans ?_
    apply (sq_le_sq₀ (abs_nonneg _) hd.le).mp
    rw [D_sq hb,sq_abs]
    exact le_add_of_nonneg_right (by positivity)
  rw [normSq_apply,dampFreq_re,dampFreq_im] at hl
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt hb.le,sq_abs]
  nlinarith only [hl,mul_nonneg hb.le (sq_nonneg σ),hd,abs_nonneg t,
    mul_nonneg hd.le (abs_nonneg t),sq_nonneg (D b (dampFreq σ τ) t),sq_abs t]

theorem D_growth (hb : 0 < b) (hσ : 0 < σ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ x y : ℝ, 1+|x|+|y| ≤
      c * (D b (dampFreq σ (x+y)) (ε*(x-y)) + 2*√b*σ) := by
  let a := (√b*σ)⁻¹
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a + (1+a+a/2)/√b + a/ε,by positivity,fun x y => ?_⟩
  let r := D b (dampFreq σ (x+y)) (ε*(x-y)) + 2*√b*σ
  have hd : 0 < D b (dampFreq σ (x+y)) (ε*(x-y)) :=
    D_pos hb (by simpa) _
  have h₁ : 1 ≤ a*r := by
    rw [show a = (√b*σ)⁻¹ from rfl,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
    unfold r
    nlinarith [mul_pos (Real.sqrt_pos.mpr hb) hσ]
  have h₂ : |ε*(x-y)| ≤ a*r := by
    rw [show a = (√b*σ)⁻¹ from rfl,← div_eq_inv_mul,le_div_iff₀ (by positivity),mul_comm]
    exact (D_t hb hσ _ _).trans (le_add_of_nonneg_right (by positivity))
  have h₃ : |x-y| ≤ a/ε*r := by
    rw [abs_mul,abs_of_pos hε] at h₂
    rw [div_mul_eq_mul_div,le_div_iff₀ hε,mul_comm]
    exact h₂
  have h₄ : |x+y| ≤ (1+a+a/2)/√b*r := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
    refine (D_τ hb hσ _ (ε*(x-y))).trans ?_
    have h' : D b (dampFreq σ (x+y)) (ε*(x-y)) ≤ r :=
      le_add_of_nonneg_right (by positivity)
    linarith only [h',h₁,h₂]
  have hx : |2*x| ≤ |x+y| + |x-y| := by
    rw [show 2*x = (x+y)+(x-y) by ring]
    exact abs_add_le _ _
  have hy : |2*y| ≤ |x+y| + |x-y| := by
    rw [show 2*y = (x+y)-(x-y) by ring]
    exact abs_sub _ _
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hx hy
  change 1+|x|+|y| ≤ _ * r
  linarith only [h₁,h₃,h₄,hx,hy]

#print axioms D_growth
end Flandrin.Shear
