module
public import RateCrossDerivative
public import IntegratedMehler
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

/-! A uniform derivative bound on a radial annulus of width 2/R. -/
noncomputable section
namespace Wigner.Fock.Rate
open Real Set MeasureTheory Wigner.Strip

variable {t s B R r a : ℝ}

theorem cross_envelope (ht : 0 < t) (hs : 0 < s) (r : ℝ) (n m : ℕ) :
    ‖cross 1 r n m‖ ≤ √(normalizer t s) * exp (-tiltAction t s*r^2+t*n+s*m) := by
  have h := tiltWeight_le ht hs r (n,m)
  apply le_of_pow_le_pow_left₀ (show 2 ≠ 0 by norm_num) (by positivity)
  rw [mul_pow,Real.sq_sqrt (normalizer_pos ht hs).le]
  apply le_of_mul_le_mul_left _ (exp_pos (-2*(t*n+s*m)))
  refine h.trans_eq ?_
  rw [mul_left_comm (exp _) (normalizer _ _),sq (exp _),←exp_add,←exp_add]
  congr 2
  ring

theorem tiltAction_pos (ht : 0 < t) (hs : 0 < s) : 0 < tiltAction t s := by
  exact div_pos (mul_pos (sub_pos.mpr (decay.below_one ht)) (sub_pos.mpr (decay.below_one hs)))
    (sub_pos.mpr (decay.product_below_one (add_pos ht hs)))

def shellFactor (t s : ℝ) := √(normalizer t s) * exp (2*tiltAction t s+s)

theorem cross_in_shell (ht : 0 < t) (hs : 0 < s) (hR : 1 ≤ R)
    (hr : |r-R| ≤ 1/R) (n m i : ℕ) (hi : i ≤ m+1) :
    ‖cross 1 r n i‖ ≤ shellFactor t s * exp (-tiltAction t s*R^2+t*n+s*m) := by
  have hR0 := zero_lt_one.trans_le hR
  have hlow := (le_div_iff₀ hR0).mp (abs_sub_le_iff.mp hr).2
  have hsq : R^2-2 ≤ r^2 := by linarith only [hlow,sq_nonneg (R-r)]
  have hcast : (i:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast hi
  refine (cross_envelope ht hs r n i).trans ?_
  unfold shellFactor
  rw [mul_assoc (√(normalizer t s)),←exp_add]
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  apply exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left hsq (tiltAction_pos ht hs).le,
    mul_le_mul_of_nonneg_left hcast hs.le]

def radialEntry (n m : ℕ) (r : ℝ) := (r:ℂ) * cross 1 r n m

def shellD (t s B : ℝ) := (1 + 4*√2*√B) * shellFactor t s

theorem shellD_pos (ht : 0 < t) (hs : 0 < s) (B : ℝ) : 0 < shellD t s B := by
  unfold shellD shellFactor
  have := normalizer_pos ht hs
  positivity

theorem shell_derivative (ht : 0 < t) (hs : 0 < s) (hR : 1 ≤ R)
    (hB : 0 < B) (hr : |r-R| ≤ 1/R) (n m : ℕ) (hm : 0 < m)
    (hb : (m:ℝ)+1 ≤ B*R^2) :
    DifferentiableAt ℝ (radialEntry n m) r ∧
    ‖deriv (radialEntry n m) r‖ ≤
      shellD t s B * R^2 * exp (-tiltAction t s*R^2+t*n+s*m) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let M := shellFactor t s * exp (-tiltAction t s*R^2+t*n+s*(m+1:ℕ))
  have hM : 0 ≤ M := by unfold M shellFactor; positivity
  have hR0 := zero_lt_one.trans_le hR
  have hR2 : 1 ≤ R^2 := one_le_pow₀ hR
  have hr' : |r| ≤ 2*R := by
    have h := (div_le_iff₀ hR0).mpr (show 1 ≤ 1*R by simpa using hR)
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp hr).1,(abs_le.mp hr).2,h,hR]
  have h1 : √((m:ℝ)+1) ≤ √B*R := by
    rw [←Real.sqrt_sq hR0.le,←Real.sqrt_mul hB.le]
    apply Real.sqrt_le_sqrt
    rw [Nat.cast_succ] at hb
    linarith only [hb]
  have h2 : √((m:ℝ)+2) ≤ √B*R := by
    rw [←Real.sqrt_sq hR0.le,←Real.sqrt_mul hB.le]
    apply Real.sqrt_le_sqrt
    rw [Nat.cast_succ] at hb
    linarith only [hb]
  have hu := cross_in_shell ht hs hR hr n (m+1)
  have hf : HasDerivAt (fun x : ℝ => (x:ℂ)) 1 r := by simpa using (hasDerivAt_id' r).ofReal_comp
  have hd := hf.fun_mul (cross_radial_deriv n m r)
  refine ⟨hd.differentiableAt,?_⟩
  unfold radialEntry
  rw [hd.deriv,one_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_mul,Complex.norm_of_nonneg (sqrt_nonneg _)]
  have hsub := norm_sub_le ((√((m:ℝ)+1):ℂ)*cross 1 r n m)
    ((√((m:ℝ)+2):ℂ)*cross 1 r n (m+2))
  rw [norm_mul,norm_mul,Complex.norm_of_nonneg (sqrt_nonneg _),
    Complex.norm_of_nonneg (sqrt_nonneg _)] at hsub
  have h3 := hsub.trans (add_le_add (mul_le_mul h1 (hu m (by omega)) (norm_nonneg _)
    (by positivity)) (mul_le_mul h2 (hu (m+2) le_rfl) (norm_nonneg _) (by positivity)))
  refine (add_le_add (hu (m+1) (by omega))
    (mul_le_mul hr' (mul_le_mul_of_nonneg_left h3 (sqrt_nonneg _)) (by positivity)
      (by positivity))).trans ?_
  unfold shellD
  unfold M at hM
  linarith only [le_mul_of_one_le_left hM hR2]

theorem shell_remainder (ht : 0 < t) (hs : 0 < s) (hB : 0 < B) (hR : 1 ≤ R)
    (n m : ℕ) (hm : 0 < m) (hb : (m:ℝ)+1 ≤ B*R^2) (ha : 0 ≤ a) (ha' : a ≤ 1/R)
    (hr : |r-R| ≤ a) :
    ‖(∫ u in R..r, radialEntry n m u) - ((r-R:ℝ):ℂ)*radialEntry n m R‖ ≤
      shellD t s B * R^2 * exp (-tiltAction t s*R^2+t*n+s*m) * a^2 := by
  let D := shellD t s B * R^2 * exp (-tiltAction t s*R^2+t*n+s*m)
  have hD : 0 ≤ D := by unfold D;have := shellD_pos ht hs B;positivity
  have hmem {x : ℝ} (h : |x-R| ≤ a) : x ∈ Icc (R-a) (R+a) :=
    ⟨by linarith only [(abs_le.mp h).1], by linarith only [(abs_le.mp h).2]⟩
  have hab {x : ℝ} (h : x ∈ Icc (R-a) (R+a)) : |x-R| ≤ a :=
    abs_le.mpr ⟨by linarith only [h.1],by linarith only [h.2]⟩
  have h0 := hmem (x:=R) (by simpa using ha)
  have hd (x : ℝ) (hx : x ∈ Icc (R-a) (R+a)) :=
    shell_derivative ht hs hR hB ((hab hx).trans ha') n m hm hb
  have he (u : ℝ) (hu : u ∈ uIoc R r) :
      ‖radialEntry n m u-radialEntry n m R‖ ≤ D*a := by
    have hu' := uIcc_subset_Icc h0 (hmem hr) (uIoc_subset_uIcc hu)
    have hh := (convex_Icc (R-a) (R+a)).norm_image_sub_le_of_norm_deriv_le
      (fun x hx => (hd x hx).1) (fun x hx => (hd x hx).2) h0 hu'
    rw [Real.norm_eq_abs] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (hab hu') hD)
  have hc : Continuous (radialEntry n m) :=
    Complex.continuous_ofReal.mul ((cross_continuous 1 n m).comp Complex.continuous_ofReal)
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const he
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,Complex.real_smul] at hi
  exact hi.trans ((mul_le_mul_of_nonneg_left hr (mul_nonneg hD ha)).trans_eq
    (by unfold D;ring))

#print axioms shell_remainder
end Wigner.Fock.Rate
