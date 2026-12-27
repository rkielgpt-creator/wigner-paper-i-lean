module
public import ShearVacuumExterior
@[expose] public section
/-! A single product of integrable functions dominates the exterior
term throughout the half-plane, with no loss at small real part. -/
noncomputable section
namespace Flandrin.Shear
open Complex MeasureTheory
open scoped Real
variable {b σ ε δ κ c r : ℝ} {d : ℕ}

private theorem inv_compare {x y c : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x ≤ c * y) :
    y⁻¹ ≤ c * x⁻¹ := by
  rw [← div_eq_mul_inv,le_div_iff₀ hx,inv_mul_eq_div,div_le_iff₀ hy]
  exact h

private theorem axis_comparison (hσ : 0 < σ) (hκ : 0 < κ) (x : ℝ) (hk : κ ≤ |x|) :
    ‖dampFreq σ x‖⁻¹ ≤ (κ⁻¹+1) * (1+|x|)⁻¹ := by
  apply inv_compare (by positivity) (norm_pos_iff.mpr (dampFreq_ne_zero hσ x))
  have h₂ := abs_im_le_norm (dampFreq σ x)
  rw [dampFreq_im] at h₂
  rw [add_mul,one_mul]
  apply add_le_add _ h₂
  rw [inv_mul_eq_div,le_div_iff₀ hκ,one_mul]
  exact hk.trans h₂

private theorem axis_share (hd : 1 ≤ d) (hσ : 0 < σ) (hc : 0 < c) (hr : 0 < r)
    (hκ : 0 < κ) (x : ℝ) (hk : κ ≤ |x|) (hx : 1+|x| ≤ c*r) :
    ‖dampFreq σ x‖⁻¹ * (r⁻¹)^((d:ℝ)/4) ≤
      ((κ⁻¹+1) * c^((d:ℝ)/4)) * (1+|x|)^(-(5/4:ℝ)) := by
  have hr' := inv_compare (by positivity) hr hx
  have hp : (r⁻¹)^((d:ℝ)/4) ≤ c^((d:ℝ)/4) * (1+|x|)^(-(1/4:ℝ)) := by
    refine (Real.rpow_le_rpow (by positivity) hr' (by positivity : 0 ≤ (d:ℝ)/4)).trans ?_
    rw [Real.mul_rpow hc.le (by positivity),Real.inv_rpow (by positivity),
      ← Real.rpow_neg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.rpow_le_rpow_of_exponent_le (by simp)
    have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  refine (mul_le_mul (axis_comparison hσ hκ x hk) hp (by positivity) (by positivity)).trans_eq ?_
  rw [show -(5/4:ℝ) = -1 + -(1/4:ℝ) by norm_num,Real.rpow_add (by positivity),
    Real.rpow_neg_one]
  ring

def exteriorWeight (d : ℕ) (ε δ κ x : ℝ) : ℝ :=
  ((κ⁻¹+1) * ((2+ε⁻¹)*(4/δ))^((d:ℝ)/4)) * (1+|x|)^(-(5/4:ℝ))

theorem exteriorWeight_integrable (d : ℕ) (ε δ κ : ℝ) :
    Integrable (exteriorWeight d ε δ κ) volume := by
  have hf : Integrable (fun x : ℝ => (1+‖x‖)^(-(5/4:ℝ))) :=
    integrable_one_add_norm (by norm_num)
  unfold exteriorWeight
  simpa only [Real.norm_eq_abs] using
    hf.const_mul ((κ⁻¹+1) * ((2+ε⁻¹)*(4/δ))^((d:ℝ)/4))

def exterior (b ε δ κ x y : ℝ) : Prop :=
  κ ≤ |x| ∧ κ ≤ |y| ∧ δ ≤ abs (|ε*(x-y)| - tubeCenter b (x+y))

theorem exterior_majorant (hd : 1 ≤ d) (hb : 1 ≤ b) (hε : 0 < ε) (hδ : 0 < δ)
    (hκ : 0 < κ) (hσ : 0 < σ) {x y : ℝ} (he : exterior b ε δ κ x y) :
    (‖dampFreq (σ/2) x‖ * ‖dampFreq (σ/2) y‖)⁻¹ *
      (D b (dampFreq σ (x+y)) (ε*(x-y)) + 2*√b*σ) ^ (-(d:ℝ)/2) ≤
      exteriorWeight d ε δ κ x * exteriorWeight d ε δ κ y := by
  let r := D b (dampFreq σ (x+y)) (ε*(x-y)) + 2*√b*σ
  let c := (2+ε⁻¹)*(4/δ)
  have hc : 0 < c := by unfold c; positivity
  have hr : 0 < r := add_pos (D_pos (zero_lt_one.trans_le hb) (by simpa) _) (by positivity)
  have h : 1+|x|+|y| ≤ c*r := exterior_growth hb hε hδ hσ x y he.2.2
  have hx : 1+|x| ≤ c*r := (le_add_of_nonneg_right (abs_nonneg y)).trans h
  have hy : 1+|y| ≤ c*r := by linarith only [h,abs_nonneg x]
  have hs : 0 < σ/2 := by positivity
  change _ * r ^ (-(d:ℝ)/2) ≤ _
  rw [neg_div,Real.rpow_neg hr.le,← Real.inv_rpow hr.le,mul_inv,
    show (d:ℝ)/2 = d/4 + d/4 by ring,Real.rpow_add (by positivity),mul_mul_mul_comm]
  exact mul_le_mul (axis_share hd hs hc hr hκ x he.1 hx) (axis_share hd hs hc hr hκ y he.2.1 hy)
    (by positivity) (by unfold exteriorWeight; positivity)

#print axioms exterior_majorant
end Flandrin.Shear
