module
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Uniform perturbation of the chord contour integrals

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team, following the planar
chapter team's argument in `research/manuscript/planar/strip.tex` lines
82-107 at 917b7d15a144a88635255775a3778744661b182d. We work on the two
boundary circles only. Identification with the ordinates at the roots is
a separate step.
-/

open Set Metric
noncomputable section
namespace Wigner.Strip.Chord

/-- The numerator uses the complex derivative of the given projection. -/
def momentIntegrand (X Y : ℂ → ℂ) (j : ℕ) (x w : ℂ) : ℂ :=
  Y w ^ j * deriv X w / (X w - x)

/-- The outer circle is traversed positively and the inner one negatively. -/
def annulusMoment (r R : ℝ) (X Y : ℂ → ℂ) (j : ℕ) (x : ℂ) : ℂ :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ •
    (circleIntegral (momentIntegrand X Y j x) 0 R - circleIntegral (momentIntegrand X Y j x) 0 r)

/-- Both powers use the same constant, independent of the direction and of x. -/
def contourConstant (r R M δ : ℝ) : ℝ :=
  (R + r) * ((3 * (M + 1) ^ 2 + (M + 1) ^ 3 / δ) / δ)

variable {r R M δ ε : ℝ} {X Y X₀ Y₀ : ℂ → ℂ} {x : ℂ} {j : ℕ}

/-- A reference gap of twice the projection error scale leaves a gap δ. -/
lemma projection_gap {u v : ℂ} (hbuf : ε ≤ δ) (hclose : ‖u - v‖ ≤ ε)
    (hsep : 2 * δ ≤ ‖v - x‖) : δ ≤ ‖u - x‖ := by
  have h := norm_sub_norm_le (v - x) (u - x)
  rw [sub_sub_sub_cancel_right, norm_sub_rev v u] at h
  linarith

private lemma numerator_close {y z d e : ℂ} {B : ℝ} (hB : 1 ≤ B)
    (hy : ‖y‖ ≤ B) (hz : ‖z‖ ≤ B) (he : ‖e‖ ≤ B)
    (hyz : ‖y - z‖ ≤ ε) (hde : ‖d - e‖ ≤ ε) (hj : j = 1 ∨ j = 2) :
    ‖z ^ j * e‖ ≤ B ^ 3 ∧ ‖y ^ j * d - z ^ j * e‖ ≤ 3 * B ^ 2 * ε := by
  have hε := (norm_nonneg _).trans hyz
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans hy
  have hp {w : ℂ} (hw : ‖w‖ ≤ B) : ‖w ^ j‖ ≤ B ^ 2 := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg w) hw j).trans
      (pow_le_pow_right₀ hB (by rcases hj with rfl | rfl <;> decide))
  have hdiff : ‖y ^ j - z ^ j‖ ≤ 2 * B * ε := by
    rcases hj with rfl | rfl
    · rw [pow_one, pow_one]
      exact hyz.trans (le_mul_of_one_le_left hε (by linarith))
    · rw [sq_sub_sq, norm_mul]
      exact mul_le_mul ((norm_add_le _ _).trans (by linarith)) hyz
        (norm_nonneg _) (by positivity)
  constructor
  · rw [norm_mul, pow_succ B 2]
    exact mul_le_mul (hp hz) he (norm_nonneg _) (sq_nonneg _)
  · rw [show y ^ j * d - z ^ j * e = y ^ j * (d - e) + (y ^ j - z ^ j) * e by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    calc
      _ ≤ B ^ 2 * ε + 2 * B * ε * B := add_le_add
        (mul_le_mul (hp hy) hde (norm_nonneg _) (sq_nonneg _))
        (mul_le_mul hdiff he (norm_nonneg _) (by positivity))
      _ = _ := by ring

private lemma fraction_close {p q u v : ℂ} {B : ℝ}
    (hδ : 0 < δ) (hu : δ ≤ ‖u‖) (hv : δ ≤ ‖v‖) (huv : ‖u - v‖ ≤ ε)
    (hq : ‖q‖ ≤ B ^ 3) (hpq : ‖p - q‖ ≤ 3 * B ^ 2 * ε) :
    ‖p / u - q / v‖ ≤ (3 * B ^ 2 + B ^ 3 / δ) / δ * ε := by
  have hu₀ := norm_pos_iff.mp (hδ.trans_le hu)
  have hv₀ := norm_pos_iff.mp (hδ.trans_le hv)
  have hε := (norm_nonneg _).trans huv
  have hq₀ := (norm_nonneg _).trans hq
  have hqv : ‖q / v‖ ≤ B ^ 3 / δ := by
    rw [norm_div]
    exact div_le_div₀ hq₀ hq hδ hv
  have h : p / u - q / v = ((p - q) - q / v * (u - v)) / u := by
    field_simp
    ring
  rw [h, norm_div, div_mul_eq_mul_div (3 * B ^ 2 + B ^ 3 / δ), add_mul]
  refine div_le_div₀ (by positivity) ((norm_sub_le _ _).trans ?_) hδ hu
  rw [norm_mul]
  exact add_le_add hpq (mul_le_mul hqv huv (norm_nonneg _) (by positivity))

lemma momentIntegrand_close {w : ℂ} (hM : 0 ≤ M) (hδ : 0 < δ)
    (hsmall : ε ≤ 1) (hbuf : ε ≤ δ)
    (hb : ‖Y₀ w‖ ≤ M ∧ ‖deriv X₀ w‖ ≤ M)
    (hclose : ‖X w - X₀ w‖ ≤ ε ∧ ‖Y w - Y₀ w‖ ≤ ε ∧ ‖deriv X w - deriv X₀ w‖ ≤ ε)
    (hsep : 2 * δ ≤ ‖X₀ w - x‖) (hj : j = 1 ∨ j = 2) :
    ‖momentIntegrand X Y j x w - momentIntegrand X₀ Y₀ j x w‖ ≤
      (3 * (M + 1) ^ 2 + (M + 1) ^ 3 / δ) / δ * ε := by
  obtain ⟨hx, hy, hd⟩ := hclose
  have hy' := (norm_le_insert' (Y w) (Y₀ w)).trans (add_le_add hb.1 (hy.trans hsmall))
  have hM' : M ≤ M + 1 := by linarith
  obtain ⟨hq, hpq⟩ := numerator_close (by linarith : 1 ≤ M + 1) hy'
    (hb.1.trans hM') (hb.2.trans hM') hy hd hj
  exact fraction_close hδ (projection_gap hbuf hx hsep)
    (by linarith : δ ≤ ‖X₀ w - x‖) (by rwa [sub_sub_sub_cancel_right]) hq hpq

lemma momentIntegrand_continuousOn {S : Set ℂ} (hX : ContinuousOn X S)
    (hY : ContinuousOn Y S) (hdX : ContinuousOn (deriv X) S)
    (hgap : ∀ w ∈ S, X w - x ≠ 0) (j : ℕ) : ContinuousOn (momentIntegrand X Y j x) S :=
  ((hY.pow j).mul hdX).div (hX.sub continuousOn_const) hgap

private lemma normalized_circle_close {f g : ℂ → ℂ} {C : ℝ}
    (hR : 0 ≤ R) (hf : ContinuousOn f (sphere 0 R)) (hg : ContinuousOn g (sphere 0 R))
    (h : ∀ w ∈ sphere 0 R, ‖f w - g w‖ ≤ C) :
    ‖(2 * Real.pi * Complex.I : ℂ)⁻¹ • (circleIntegral f 0 R - circleIntegral g 0 R)‖ ≤ R * C := by
  rw [← circleIntegral.integral_sub (hf.circleIntegrable hR) (hg.circleIntegrable hR)]
  exact circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR h

/-- Uniform estimate for the two normalized contour moments. Only reference
bounds are needed for Y and X'. The reference gap controls the perturbed
denominator, so both circle integrability statements follow from continuity. -/
theorem annulusMoment_close (hr : 0 ≤ r) (hR : 0 ≤ R) (hM : 0 ≤ M) (hδ : 0 < δ)
    (hsmall : ε ≤ 1) (hbuf : ε ≤ δ)
    (hX : ContinuousOn X (sphere 0 r ∪ sphere 0 R))
    (hY : ContinuousOn Y (sphere 0 r ∪ sphere 0 R))
    (hdX : ContinuousOn (deriv X) (sphere 0 r ∪ sphere 0 R))
    (hX₀ : ContinuousOn X₀ (sphere 0 r ∪ sphere 0 R))
    (hY₀ : ContinuousOn Y₀ (sphere 0 r ∪ sphere 0 R))
    (hdX₀ : ContinuousOn (deriv X₀) (sphere 0 r ∪ sphere 0 R))
    (hb : ∀ w ∈ sphere 0 r ∪ sphere 0 R, ‖Y₀ w‖ ≤ M ∧ ‖deriv X₀ w‖ ≤ M)
    (hclose : ∀ w ∈ sphere 0 r ∪ sphere 0 R,
      ‖X w - X₀ w‖ ≤ ε ∧ ‖Y w - Y₀ w‖ ≤ ε ∧ ‖deriv X w - deriv X₀ w‖ ≤ ε)
    (hsep : ∀ w ∈ sphere 0 r ∪ sphere 0 R, 2 * δ ≤ ‖X₀ w - x‖)
    (hj : j = 1 ∨ j = 2) :
    ‖annulusMoment r R X Y j x - annulusMoment r R X₀ Y₀ j x‖ ≤
      contourConstant r R M δ * ε := by
  have hf := momentIntegrand_continuousOn hX hY hdX (x := x)
    (fun w hw => norm_pos_iff.mp (hδ.trans_le
      (projection_gap hbuf (hclose w hw).1 (hsep w hw)))) j
  have hg := momentIntegrand_continuousOn hX₀ hY₀ hdX₀ (x := x)
    (fun w hw => norm_pos_iff.mp ((by positivity : 0 < 2 * δ).trans_le (hsep w hw))) j
  have h (w : ℂ) (hw : w ∈ sphere 0 r ∪ sphere 0 R) :=
    momentIntegrand_close hM hδ hsmall hbuf (hb w hw) (hclose w hw) (hsep w hw) hj
  have houter := normalized_circle_close hR (hf.mono subset_union_right)
    (hg.mono subset_union_right) (fun w hw => h w (Or.inr hw))
  have hinner := normalized_circle_close hr (hf.mono subset_union_left)
    (hg.mono subset_union_left) (fun w hw => h w (Or.inl hw))
  rw [annulusMoment, annulusMoment, ← smul_sub, sub_sub_sub_comm, smul_sub]
  refine (norm_sub_le _ _).trans ((add_le_add houter hinner).trans ?_)
  rw [contourConstant, ← add_mul, mul_assoc]

end Wigner.Strip.Chord
