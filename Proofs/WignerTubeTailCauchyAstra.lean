module
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic

@[expose] public section
/-! A positive majorant for both signed branches of a tube.
Its mass is independent of the horizontal scale, the moving centre, and
the possibly nonconstant vertical scale. -/
noncomputable section
namespace Flandrin.OpposingGlobal.Tail
open MeasureTheory Real

def density (a x : ℝ) : ℝ := a/(a^2+x^2)

theorem density_nonneg {a : ℝ} (ha : 0 < a) (x : ℝ) : 0 ≤ density a x := by
  unfold density; positivity

theorem density_mass {a : ℝ} (ha : 0 < a) (z : ℝ) :
    (∫ x : ℝ, density a (x-z)) = π := by
  have hf : density a = fun x => a⁻¹ * (1 + (a⁻¹*x)^2)⁻¹ := by
    ext x
    unfold density
    field_simp
  rw [integral_sub_right_eq_self (density a) z, hf, integral_const_mul,
    integral_univ_inv_one_add_mul_sq, abs_of_pos (by positivity : 0 < a⁻¹)]
  field_simp

theorem density_integrable {a : ℝ} (ha : 0 < a) (z : ℝ) :
    Integrable (fun x : ℝ => density a (x-z)) := by
  by_contra h
  exact pi_ne_zero ((density_mass ha z).symm.trans (integral_undef h))

def envelope (w : ℝ) (v c : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  density w p.1 * (density (v p.1) (p.2-c p.1) + density (v p.1) (p.2- -c p.1))

theorem envelope_nonneg {w : ℝ} {v : ℝ → ℝ} (hw : 0 < w) (hv : ∀ x, 0 < v x)
    (c : ℝ → ℝ) (p : ℝ × ℝ) : 0 ≤ envelope w v c p :=
  mul_nonneg (density_nonneg hw _) (add_nonneg (density_nonneg (hv _) _) (density_nonneg (hv _) _))

theorem envelope_single {w : ℝ} {v : ℝ → ℝ} (hw : 0 < w) (hv : ∀ x, 0 < v x)
    (c : ℝ → ℝ) (p : ℝ × ℝ) :
    density w p.1 * density (v p.1) (|p.2|-c p.1) ≤ envelope w v c p := by
  refine mul_le_mul_of_nonneg_left ?_ (density_nonneg hw _)
  rcases le_total 0 p.2 with ht|ht
  · rw [abs_of_nonneg ht]
    exact le_add_of_nonneg_right (density_nonneg (hv _) _)
  · rw [abs_of_nonpos ht, show -p.2 - c p.1 = -(p.2- -c p.1) by ring]
    simp only [density, neg_sq]
    exact le_add_of_nonneg_left (density_nonneg (hv _) _)

theorem envelope_fiber {w : ℝ} {v : ℝ → ℝ} (hv : ∀ x, 0 < v x)
    (c : ℝ → ℝ) (x : ℝ) :
    (∫ y : ℝ, envelope w v c (x,y)) = density w x * (π+π) := by
  simp only [envelope]
  rw [integral_const_mul, integral_add (density_integrable (hv x) _) (density_integrable (hv x) _),
    density_mass (hv x), density_mass (hv x)]

theorem envelope_integrable {w : ℝ} {v c : ℝ → ℝ} (hw : 0 < w) (hv : ∀ x, 0 < v x)
    (hm : Measurable v) (hc : Measurable c) :
    Integrable (envelope w v c) (volume : Measure (ℝ × ℝ)) := by
  have hf : Measurable (envelope w v c) := by unfold envelope density; fun_prop
  refine (integrable_prod_iff (μ:=volume) (ν:=volume) hf.aestronglyMeasurable).2 ⟨?_,?_⟩
  · exact Filter.Eventually.of_forall (fun x =>
      ((density_integrable (hv x) (c x)).add (density_integrable (hv x) (-c x))).const_mul (density w x))
  · simp only [Real.norm_eq_abs, abs_of_nonneg (envelope_nonneg hw hv c _), envelope_fiber hv]
    simpa only [sub_zero] using (density_integrable hw 0).mul_const (π+π)

theorem envelope_mass {w : ℝ} {v c : ℝ → ℝ} (hw : 0 < w) (hv : ∀ x, 0 < v x)
    (hm : Measurable v) (hc : Measurable c) :
    (∫ p : ℝ × ℝ, envelope w v c p) = 2 * π^2 := by
  refine (integral_prod (μ:=volume) (ν:=volume) _ (envelope_integrable hw hv hm hc)).trans ?_
  simp only [envelope_fiber hv, integral_mul_const]
  have hw' : (∫ x, density w x) = π := by simpa using density_mass hw 0
  rw [hw']; ring

theorem high_comparison {w σ τ U y X K : ℝ} (hw : 0 < w) (hσ : 0 < σ)
    (ht : |τ| ≤ U) (hwU : w ≤ U) (hX : 0 ≤ X) (h : X * U^3 * (σ+|y|)^2 ≤ K) :
    X ≤ 2*K/(w^2*σ) * (density w τ * density σ y) := by
  have hU := hw.trans_le hwU
  have h1 : w^2+τ^2 ≤ 2*U^2 := by
    nlinarith only [pow_le_pow_left₀ hw.le hwU 2, pow_le_pow_left₀ (abs_nonneg τ) ht 2, sq_abs τ]
  have h2 : σ^2+y^2 ≤ (σ+|y|)^2 := by nlinarith only [mul_nonneg hσ.le (abs_nonneg y), sq_abs y]
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul hwU h1
    (by positivity) hU.le) h2 (by positivity) (by positivity)) hX
  unfold density
  field_simp
  nlinarith only [h3,h]

theorem detuned_comparison {v σ τ U y X K : ℝ} (hv : 0 < v) (hσ : 0 < σ)
    (ht : |τ| ≤ U) (hU : 1 ≤ U) (hvy : v ≤ |y|) (hX : 0 ≤ X)
    (h : X * U^3 * (σ+|y|)^2 ≤ K) :
    X ≤ 4*K/(U*v) * (density 1 τ * density v y) := by
  have h1 : (1:ℝ)^2+τ^2 ≤ 2*U^2 := by
    nlinarith only [pow_le_pow_left₀ zero_le_one hU 2, pow_le_pow_left₀ (abs_nonneg τ) ht 2, sq_abs τ]
  have h2 : v^2+y^2 ≤ 2*(σ+|y|)^2 := by
    nlinarith only [pow_le_pow_left₀ hv.le hvy 2, mul_nonneg hσ.le (abs_nonneg y), sq_abs y,
      sq_nonneg σ]
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul h1 h2 (by positivity) (by positivity)) (show 0 ≤ U by linarith)) hX
  unfold density
  field_simp
  nlinarith only [h3,h]

end Flandrin.OpposingGlobal.Tail
