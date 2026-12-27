module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! The single-frequency normalized radii of the canonical planar theorem
bp:local. The open-strip supremum is computed as a least upper bound,
without treating the endpoint on the imaginary axis as an interior point. -/
noncomputable section
namespace Wigner.Oval.Ripple
open Real Set Filter Topology

variable {a b : ℝ} {k : ℕ}

/-- Coefficient of both the constant shift and the harmonic. -/
def amplitude (a : ℝ) (k : ℕ) := exp (-a*k) / (1 - exp (-a*k))

/-- The exact width of the radial range on the real axis. -/
def thickness (a : ℝ) (k : ℕ) := 2 * amplitude a k

/-- The radius is normalized to have minimum one. -/
def radius (a : ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  1 + (amplitude a k : ℂ) * (1 + Complex.cos (k * z))

def stripSize (a b : ℝ) (k : ℕ) := amplitude a k * (1 + cosh (k*b))

theorem denominator_pos (ha : 0 < a) (hk : 0 < k) : 0 < 1 - exp (-a*k) :=
  sub_pos.mpr (exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos ha)
    (Nat.cast_pos.mpr hk)))

theorem amplitude_pos (ha : 0 < a) (hk : 0 < k) : 0 < amplitude a k :=
  div_pos (exp_pos _) (denominator_pos ha hk)

theorem thickness_pos (ha : 0 < a) (hk : 0 < k) : 0 < thickness a k :=
  mul_pos two_pos (amplitude_pos ha hk)

theorem radius_eq (ha : 0 < a) (hk : 0 < k) (z : ℂ) :
    radius a k z = (1 + (exp (-a*k) : ℂ) * Complex.cos (k * z)) /
      (1 - (exp (-a*k) : ℂ)) := by
  have hn : (1 : ℂ) - exp (-a*k) ≠ 0 := by
    simpa using Complex.ofReal_ne_zero.mpr (denominator_pos ha hk).ne'
  unfold radius amplitude
  rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one]
  rw [eq_div_iff hn, add_mul, mul_right_comm (_ / _), div_mul_cancel₀ _ hn]
  ring

theorem radius_periodic (a : ℝ) (k : ℕ) :
    Function.Periodic (radius a k) (2 * (π : ℂ)) := by
  intro z
  rw [radius, radius, mul_add (k:ℂ) z, Complex.cos_add_nat_mul_two_pi]

theorem radius_half_period (a : ℝ) (n : ℕ) :
    Function.Periodic (radius a (2*n)) (π : ℂ) := by
  intro z
  have he : (↑(2*n) : ℂ) * (z + π) = ↑(2*n) * z + ↑n * (2 * π) := by
    push_cast
    ring
  rw [radius, radius, he, Complex.cos_add_nat_mul_two_pi]

theorem radius_analytic (a : ℝ) (k : ℕ) (z : ℂ) : AnalyticAt ℂ (radius a k) z := by
  unfold radius
  exact analyticAt_const.add (analyticAt_const.mul (analyticAt_const.add
    (Complex.analyticAt_cos.comp (analyticAt_const.mul analyticAt_id))))

theorem radius_real (a : ℝ) (k : ℕ) (t : ℝ) :
    radius a k t = ↑(1 + amplitude a k * (1 + cos (k*t)) : ℝ) := by
  unfold radius
  push_cast
  rfl

theorem radius_bounds (ha : 0 < a) (hk : 0 < k) (t : ℝ) :
    (radius a k t).re ∈ Icc 1 (1 + thickness a k) := by
  rw [radius_real, Complex.ofReal_re, thickness]
  have h := (amplitude_pos ha hk).le
  exact ⟨le_add_of_nonneg_right (mul_nonneg h (by linarith [neg_one_le_cos ((k:ℝ)*t)])),
    add_le_add_right (by linarith [mul_le_mul_of_nonneg_left (cos_le_one ((k:ℝ)*t)) h]) _⟩

theorem radius_extrema (ha : 0 < a) (hk : 0 < k) :
    IsLeast (range fun t : ℝ => (radius a k t).re) 1 ∧
    IsGreatest (range fun t : ℝ => (radius a k t).re) (1 + thickness a k) := by
  have hk' := (Nat.cast_pos (α := ℝ)).mpr hk
  refine ⟨⟨⟨π / k,?_⟩,?_⟩,⟨⟨0,?_⟩,?_⟩⟩
  · dsimp only
    rw [radius_real,Complex.ofReal_re,mul_div_cancel₀ _ hk'.ne',cos_pi]
    ring
  · rintro _ ⟨t,rfl⟩
    exact (radius_bounds ha hk t).1
  · dsimp only
    rw [radius_real,Complex.ofReal_re,mul_zero,cos_zero,thickness]
    ring
  · rintro _ ⟨t,rfl⟩
    exact (radius_bounds ha hk t).2

private theorem cosh_bound {x y : ℝ} (h : |x| ≤ y) : cosh x ≤ cosh y := by
  have h₁ := sub_nonneg.mpr (exp_le_exp.mpr (abs_le.mp h).2)
  have h₂ : 0 ≤ 1 - exp (-(x+y)) := sub_nonneg.mpr
    (exp_le_one_iff.mpr (by linarith [(abs_le.mp h).1]))
  have h₃ := mul_nonneg h₁ h₂
  rw [sub_mul, mul_sub, mul_sub, ← exp_add, ← exp_add,
    show y + -(x+y) = -x by ring, show x + -(x+y) = -y by ring] at h₃
  rw [cosh_eq,cosh_eq]
  linarith

private theorem norm_cos_bound (z : ℂ) : ‖Complex.cos z‖ ≤ cosh z.im := by
  have h := norm_add_le (Complex.exp (z * Complex.I)) (Complex.exp (-z * Complex.I))
  rw [Complex.norm_exp, Complex.norm_exp, Complex.mul_I_re, Complex.mul_I_re,
    Complex.neg_im, neg_neg] at h
  rw [Complex.cos, norm_div, Complex.norm_ofNat, cosh_eq]
  linarith

theorem radius_bound (ha : 0 < a) (hk : 0 < k) {z : ℂ} (hz : |z.im| ≤ b) :
    ‖radius a k z - 1‖ ≤ stripSize a b k := by
  have hc : ‖Complex.cos (k * z)‖ ≤ cosh (k*b) := by
    refine (norm_cos_bound _).trans (cosh_bound ?_)
    simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero,
      abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg k)
  rw [radius, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (amplitude_pos ha hk), stripSize]
  apply mul_le_mul_of_nonneg_left _ (amplitude_pos ha hk).le
  exact (norm_add_le _ _).trans (by rw [norm_one]; gcongr)

theorem imaginary_value (ha : 0 < a) (hk : 0 < k) (y : ℝ) :
    ‖radius a k (y * Complex.I) - 1‖ = stripSize a y k := by
  have h : 0 < 1 + cosh (k*y) := add_pos one_pos (cosh_pos _)
  rw [radius, add_sub_cancel_left, ← mul_assoc, Complex.cos_mul_I, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, ← Complex.ofReal_cosh, ← Complex.ofReal_one, ← Complex.ofReal_add,
    norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (amplitude_pos ha hk), abs_of_pos h, stripSize]

/-- Exact norm on the open strip, including the limiting lower bound. -/
theorem strip_isLUB (ha : 0 < a) (hk : 0 < k) (hb : 0 < b) :
    IsLUB ((fun z => ‖radius a k z - 1‖) '' {z : ℂ | |z.im| < b}) (stripSize a b k) := by
  constructor
  · rintro _ ⟨z,hz,rfl⟩
    exact radius_bound ha hk (le_of_lt hz)
  · intro d hd
    have hc : Continuous (fun y : ℝ => stripSize a y k) := by unfold stripSize; fun_prop
    apply le_of_tendsto (hc.continuousWithinAt (s := Iio b) (x := b))
    filter_upwards [Ioo_mem_nhdsLT hb] with y hy
    rw [← imaginary_value ha hk]
    refine hd ⟨y * Complex.I,?_,rfl⟩
    simpa only [mem_ofPred_eq,Complex.mul_I_im,Complex.ofReal_re,abs_of_pos hy.1] using hy.2

#print axioms radius_eq
#print axioms radius_half_period
#print axioms radius_extrema
#print axioms strip_isLUB

end Wigner.Oval.Ripple
