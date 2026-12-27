module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
Paper I supplement, center of Proposition 6.1. Exact two-point
comparisons for the two critical phases, with constants displayed.
For the low-frequency input the factor x/y from the dilation ratio
cancels the 1/(xy) phase gap, including when the scales are far apart.
-/
noncomputable section
namespace Flandrin.OpposingCenter
open Real

def root (b x : ℝ) := √(1+b*x^2)
def alpha (b x : ℝ) := x / (2*(1+root b x))
def beta (b x : ℝ) := -(1+root b x) / (2*b*x)
def phaseCost (b : ℝ) := 2*(1+√(1+4*b))^2 + 8*b

variable {x y b q : ℝ}

theorem phaseCost_one (hb : 1 ≤ b) : 1 ≤ phaseCost b := by
  unfold phaseCost
  linarith only [hb,sq_nonneg (1+√(1+4*b))]

theorem phaseCost_eight (b : ℝ) : 8*b ≤ phaseCost b :=
  le_add_of_nonneg_left (by positivity)

theorem root_order (hb : 1 ≤ b) (hx : 0 < x) (hxy : x ≤ y) :
    x * root b y ≤ y * root b x := by
  have hy := hx.trans_le hxy
  unfold root
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  linarith only [pow_le_pow_left₀ hx.le hxy 2]

theorem root_bound (hb : 1 ≤ b) (hq : 1 ≤ q) (hx : 0 < x) (h : x ≤ 2*q) :
    1 + root b x ≤ q*(1+√(1+4*b)) := by
  rw [mul_add,mul_one]
  refine add_le_add hq ?_
  unfold root
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  have hb₀ := zero_le_one.trans hb
  linarith only [one_le_pow₀ hq (n:=2),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le h 2) hb₀]

theorem alpha_gap (hb : 1 ≤ b) (hq : 1 ≤ q) (hx : 0 < x) (hxy : x ≤ y)
    (hy : y ≤ 2*q) :
    y - x ≤ phaseCost b * q^2 * |alpha b y - alpha b x| := by
  have he : 2*(1+root b x)*(1+root b y)*(alpha b y - alpha b x) =
      y - x + (y*root b x - x*root b y) := by
    have h₁ : 0 < 1+root b x := by unfold root; positivity
    have h₂ : 0 < 1+root b y := by unfold root; positivity
    unfold alpha
    field_simp
    ring
  have h₀ : 0 ≤ 2*(1+root b x)*(1+root b y) := by unfold root; positivity
  have hc : 2*(1+root b x)*(1+root b y) ≤ phaseCost b * q^2 := by
    have hp := mul_le_mul
      (mul_le_mul_of_nonneg_left (root_bound hb hq hx (hxy.trans hy)) (by norm_num : (0:ℝ) ≤ 2))
      (root_bound hb hq (hx.trans_le hxy) hy) (by unfold root; positivity) (by positivity)
    refine hp.trans ?_
    unfold phaseCost
    linarith only [mul_nonneg (zero_le_one.trans hb) (sq_nonneg q)]
  exact (le_add_of_nonneg_right (sub_nonneg.mpr (root_order hb hx hxy))).trans
    (he.ge.trans ((mul_le_mul_of_nonneg_left (le_abs_self _) h₀).trans
      (mul_le_mul_of_nonneg_right hc (abs_nonneg _))))

theorem beta_gap (hb : 1 ≤ b) (hx : 0 < x) (hxy : x ≤ y) :
    y - x ≤ 2*b*x*y*|beta b y - beta b x| := by
  have hy := hx.trans_le hxy
  have he : 2*b*x*y*(beta b y - beta b x) = y - x + (y*root b x - x*root b y) := by
    unfold beta
    field_simp
    ring
  exact (le_add_of_nonneg_right (sub_nonneg.mpr (root_order hb hx hxy))).trans
    (he.ge.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)))

theorem beta_gap_large (hb : 1 ≤ b) (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 2*q) :
    y - x ≤ phaseCost b * q^2 * |beta b y - beta b x| := by
  have hq := (hx.trans_le (hxy.trans hy))
  have hp := mul_le_mul (hxy.trans hy) hy (hx.trans_le hxy).le hq.le
  refine (beta_gap hb hx hxy).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  linarith only [mul_le_mul_of_nonneg_left hp (zero_le_one.trans hb),
    mul_le_mul_of_nonneg_right (phaseCost_eight b) (sq_nonneg q)]

#print axioms alpha_gap
#print axioms beta_gap
#print axioms beta_gap_large
end Flandrin.OpposingCenter
