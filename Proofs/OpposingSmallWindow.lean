module
public import OpposingSmallRadii

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

variable {β δ μ A r R l h s U V : ℝ}

/-- For support in an annulus with squared radial endpoints l,h, shrinking
the output coordinate x to radius √(l/2) leaves y in a fixed annulus. -/
theorem annulus_from_total {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hl : 0 < l) (h₁ : l ≤ x^2+y^2) (h₂ : x^2+y^2 ≤ h)
    (hs : x ≤ Real.sqrt (l/2)) :
    Real.sqrt (l/2) ≤ y ∧ y ≤ Real.sqrt h := by
  have h₃ := pow_le_pow_left₀ hx hs 2
  rw [Real.sq_sqrt (half_pos hl).le] at h₃
  have hn : 0 ≤ h := by linarith [sq_nonneg x,sq_nonneg y]
  constructor
  · by_contra! hlt
    have ht := mul_pos (sub_pos.mpr hlt) (add_pos_of_pos_of_nonneg
      (Real.sqrt_pos.mpr (half_pos hl)) hy)
    linarith only [Real.sq_sqrt (half_pos hl).le,h₁,h₃,ht]
  · by_contra! hlt
    have ht := mul_pos (sub_pos.mpr hlt)
      (add_pos_of_pos_of_nonneg ((Real.sqrt_nonneg h).trans_lt hlt) (Real.sqrt_nonneg h))
    linarith only [Real.sq_sqrt hn,h₂,sq_nonneg x,ht]

/-- Frequency support parameters in their order of selection. R is the
outer radius of the position shell in Y, r the inner frequency radius
for the multiplier. The support enlarged to 2R is used below. -/
structure SupportChoice (A R r s γ₀ : ℝ) : Prop where
  out_pos : 0 < s
  gamma_pos : 0 < γ₀
  margin : 2*A*s + γ₀*(2*R) < π*r

theorem support_choice (hA : 1 ≤ A) (hR : 0 < R) (hr : 0 < r) (hl : 0 < l) :
    ∃ s γ₀ : ℝ, s ≤ l ∧ SupportChoice A R r s γ₀ := by
  have ha : 0 < A := zero_lt_one.trans_le hA
  let s := min l (π*r/(8*A))
  let γ₀ := π*r/(8*R)
  have hs : 0 < s := by unfold s; positivity
  have hg : 0 < γ₀ := by unfold γ₀; positivity
  refine ⟨s,γ₀,min_le_left _ _,hs,hg,?_⟩
  have ht : s * (8*A) ≤ π*r :=
    (le_div_iff₀ (by positivity : 0 < 8*A)).mp (min_le_right _ _)
  have hu : γ₀*(8*R) = π*r := div_mul_cancel₀ _ (by positivity)
  linarith only [ht,hu,mul_pos Real.pi_pos hr]

theorem SupportChoice.separation {γ₀ a γ : ℝ} (h : SupportChoice A R r s γ₀)
    (hR : 0 < R) (ha : |a| ≤ A) (hg : |γ| ≤ γ₀) :
    2* |a| *s + |γ| *(2*R) < π*r := by
  refine lt_of_le_of_lt ?_ h.margin
  exact add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by norm_num)) h.out_pos.le)
    (mul_le_mul_of_nonneg_right hg (by positivity))

#print axioms annulus_from_total
#print axioms support_choice
#print axioms SupportChoice.separation
end Flandrin.OpposingTemporal.Stationary.Low
