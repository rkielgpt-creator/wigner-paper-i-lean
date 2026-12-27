module
public import FixedCountCubicCost

@[expose] public section

/-! # A single first difference controls the smallest coordinate -/
noncomputable section
namespace Flandrin.FixedCount.Difference
open MeasureTheory Set WignerPaperIFixedEuler Augmented Oscillator Oscillation

theorem triple_cost {R x y z a b c : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R)
    (hb : |b| ≤ R) (hc : |c| ≤ R) :
    |x*y*z-a*b*c| ≤ (|x-a|+|y-b|+|z-c|)*R^2 := by
  have hR := (abs_nonneg _).trans hx
  rw [show x*y*z-a*b*c = ((x-a)*(b*c)+(y-b)*(x*c))+(z-c)*(x*y) by ring,
    add_mul,add_mul]
  apply (abs_add_le _ _).trans
  refine add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_
  · rw [abs_mul,abs_mul,sq];gcongr
  · rw [abs_mul,abs_mul,sq];gcongr
  · rw [abs_mul,abs_mul,sq];gcongr

variable {ρ ι : Type*} [Fintype ρ] [Fintype ι]

theorem sum_triple (s : ι → ℝ) :
    ∑ i, ∑ j, ∑ k, (s i+s j+s k) = 3*(Fintype.card ι:ℝ)^2*(∑ i, s i) := by
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← Finset.mul_sum]
  ring

theorem cubic_cost (T : ι → ι → ι → ℝ) (ht : ∀ i j k, |T i j k| ≤ 4)
    {y z : ι → ℝ} {R : ℝ} (hy : ∀ k, |y k| ≤ R) (hz : ∀ k, |z k| ≤ R) :
    |rescaledCubic T y - rescaledCubic T z| ≤
      (Fintype.card ι:ℝ)^2*(R^2*(∑ i,|y i-z i|)) := by
  unfold rescaledCubic
  rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/12)]
  simp only [← Finset.sum_sub_distrib]
  calc
    _ ≤ 1/12 * ∑ i, ∑ j, ∑ k,
        4*((|y i-z i|+|y j-z j|+|y k-z k|)*R^2) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [show T i j k*y i*y j*y k-T i j k*z i*z j*z k =
        T i j k*(y i*y j*y k-z i*z j*z k) by ring,abs_mul]
      exact mul_le_mul (ht _ _ _) (triple_cost (hy i) (hy j) (hz j) (hz k))
        (abs_nonneg _) (by norm_num)
    _ = _ := by
      simp only [← Finset.mul_sum,← Finset.sum_mul]
      rw [sum_triple (fun i => |y i-z i|)]
      ring

theorem exp_contract {x y : ℂ} (hx : x.re ≤ 0) (hy : y.re ≤ 0) :
    ‖Complex.exp x-Complex.exp y‖ ≤ ‖x-y‖ := by
  have hs : Convex ℝ {z : ℂ | z.re ≤ 0} :=
    convex_halfSpace_le (Complex.reCLM.toLinearMap.isLinear) 0
  have h := hs.norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (Complex.hasDerivAt_exp t).differentiableAt)
    (C := 1) (fun t ht => by rw [(Complex.hasDerivAt_exp t).deriv,Complex.norm_exp]
                             exact Real.exp_le_one_iff.mpr ht)
    (show y ∈ {z : ℂ | z.re ≤ 0} from hy) (show x ∈ {z : ℂ | z.re ≤ 0} from hx)
  simpa only [one_mul] using h

def multiplier (T : ι → ι → ι → ℝ) (energy : ρ → ℝ) (a : ρ → ι → ℝ) (y : ι → ℝ) :=
  Complex.exp (↑(-damping a y/2)+↑(phase T energy a y)*Complex.I)

theorem multiplier_norm (T : ι → ι → ι → ℝ) (energy : ρ → ℝ) (a : ρ → ι → ℝ) (y : ι → ℝ) :
    ‖multiplier T energy a y‖ ≤ 1 := by
  rw [multiplier,Complex.exp_add,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,
    Complex.norm_exp,Complex.ofReal_re]
  exact damping_le_one a _

theorem multiplier_split (T : ι → ι → ι → ℝ) (energy : ρ → ℝ) (a : ρ → ι → ℝ)
    (y z : ι → ℝ) :
    ‖multiplier T energy a y-multiplier T energy a z‖ ≤ |damping a y-damping a z|/2 +
      |phase T energy a y-phase T energy a z| := by
  have hn (v : ι → ℝ) :
      (↑(-damping a v/2)+↑(phase T energy a v)*Complex.I).re ≤ 0 := by
    have h : 0 ≤ damping a v := Z_nonneg (rows a v)
    simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.ofReal_im,
      zero_mul,mul_zero,sub_zero,add_zero]
    linarith only [h]
  refine (exp_contract (hn y) (hn z)).trans ?_
  rw [add_sub_add_comm,← Complex.ofReal_sub,← sub_mul,← Complex.ofReal_sub]
  apply (norm_add_le _ _).trans_eq
  rw [Complex.norm_real,norm_mul,Complex.norm_real,Complex.norm_I,mul_one,
    Real.norm_eq_abs,Real.norm_eq_abs,← sub_div,neg_sub_neg,abs_div,abs_sub_comm]
  norm_num

variable {T : ι → ι → ι → ℝ} {E : ρ → ℝ} {a : ρ → ι → ℝ} {U : ι → ℝ}

theorem Normal.multiplier_cost (h : Normal T E a U) (j : ι)
    {y z : ι → ℝ} {R : ℝ} (hR : 1 ≤ R) (hy : ∀ k, |y k| ≤ R) (hz : ∀ k, |z k| ≤ R)
    (he : ∀ i, i ≠ j → y i = z i) :
    ‖multiplier T E a y-multiplier T E a z‖ ≤
      3*((Fintype.card ι:ℝ)^2*(R^2*|y j-z j|)) := by
  have hd (i : ρ) : rowArg a y i-rowArg a z i = a i j*(y j-z j) := by
    unfold rowArg
    rw [← Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)
      (fun i _ hi => by rw [he i hi,sub_self]),mul_sub]
  have h₁ := damping_variation a j y z h.nonneg
    (S := 1) (fun k => by rw [one_pow];exact h.square k) (zero_le_one.trans hR) hy hz hd
  rw [one_pow,one_mul] at h₁
  have h₂ := cubic_cost T h.tensor hy hz
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)
    (fun i _ hi => by rw [he i hi,sub_self,abs_zero])] at h₂
  have h₃ := h.arctan_cost j hy hz hd
  have hm : 1 ≤ (Fintype.card ι:ℝ) := by
    let : Nonempty ι := ⟨j⟩
    exact_mod_cast Fintype.card_pos (α := ι)
  have hc := mul_le_mul_of_nonneg_right
    (mul_le_mul (le_self_pow₀ hm (by decide : (2:ℕ) ≠ 0))
      (le_self_pow₀ hR (by decide : (2:ℕ) ≠ 0)) (zero_le_one.trans hR) (sq_nonneg _))
    (abs_nonneg (y j-z j))
  apply (multiplier_split _ _ _ _ _).trans
  rw [phase,phase,add_sub_add_comm]
  apply (add_le_add_right (abs_add_le _ _) _).trans
  linarith only [h₁,h₂,h₃,hc]

#print axioms Normal.multiplier_cost
end Flandrin.FixedCount.Difference
