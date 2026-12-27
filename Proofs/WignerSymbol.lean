module
public import WignerDecay

@[expose] public section

/-! Ridge symbols integrable against one polynomial weight may have local singularities. -/
noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Filter Set Topology
open scoped ComplexConjugate SchwartzMap

private theorem weight_comparison (q p x y : ℝ) (m : ℕ) (hr : x^2+y^2 = q^2+p^2) :
    (1+q^2)^m*(1+p^2) ≤ 3^(m+1) * (1+|x|^(2*(m+1))+|y|^(2*(m+1))) := by
  let r := max 1 (max (x^2) (y^2))
  have h₁ : 1 ≤ r := le_max_left _ _
  have hx : x^2 ≤ r := le_max_of_le_right (le_max_left _ _)
  have hy : y^2 ≤ r := le_max_of_le_right (le_max_right _ _)
  have hq : 1+q^2 ≤ 3*r := by linarith only [h₁,hx,hy,hr,sq_nonneg p]
  have hp : 1+p^2 ≤ 3*r := by linarith only [h₁,hx,hy,hr,sq_nonneg q]
  calc
    _ ≤ (3*r)^m*(3*r) := by gcongr
    _ = 3^(m+1)*r^(m+1) := by rw [← pow_succ, mul_pow]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold r
      rw [max_pow_of_nonneg (by norm_num) (by positivity),
        max_pow_of_nonneg (sq_nonneg _) (sq_nonneg _), one_pow,
        pow_mul (|x|), pow_mul (|y|), sq_abs, sq_abs]
      exact max_le (by linarith only [show 0 ≤ (x^2)^(m+1) by positivity,
        show 0 ≤ (y^2)^(m+1) by positivity])
        (max_le (by linarith only [show 0 ≤ (y^2)^(m+1) by positivity])
          (by linarith only [show 0 ≤ (x^2)^(m+1) by positivity]))

theorem wigner_ray_weight {h : ℝ} (hh : 0 < h) (f g : 𝓢(ℝ, ℂ)) (m : ℕ) :
    ∃ C : ℝ, ∀ t q p : ℝ, ‖wignerLp h (f.toLp 2) (g.toLp 2) (ray t q p)‖ ≤
      C * (((1+q^2)^m)⁻¹ * (1+p^2)⁻¹) := by
  obtain ⟨a,ha⟩ := wigner_position_bound hh f g 0
  obtain ⟨b,hb⟩ := wigner_position_bound hh f g (2*(m+1))
  obtain ⟨c,hc⟩ := wigner_momentum_bound hh f g (2*(m+1))
  refine ⟨3^(m+1)*(a+b+c),?_⟩
  intro t q p
  rw [wignerLp_schwartz, ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  let x := (ray t q p).re
  let y := (ray t q p).im
  apply (mul_le_mul_of_nonneg_right (weight_comparison q p x y m (ray_sq t q p)) (norm_nonneg _)).trans
  rw [mul_assoc, add_mul, add_mul, one_mul]
  have h₀ := ha x y
  rw [pow_zero, one_mul] at h₀
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₀ (hb x y)) (hc x y)) (by positivity)

def RidgeSymbol (b : ℝ → ℂ) : Prop :=
  Measurable b ∧ ∃ m : ℕ, Integrable (fun q : ℝ => ‖b q‖ * ((1+q^2)^m)⁻¹)

theorem ridgeSymbol_of_bounded {b : ℝ → ℂ} (hb : Measurable b)
    {M : ℝ} (hM : ∀ q : ℝ, ‖b q‖ ≤ M) : RidgeSymbol b := by
  refine ⟨hb,1,?_⟩
  simp only [pow_one]
  apply (integrable_inv_one_add_sq.const_mul M).mono'
  · exact hb.norm.aestronglyMeasurable.mul integrable_inv_one_add_sq.aestronglyMeasurable
  filter_upwards with q
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (hM q) (by positivity)

theorem ray_symbol_integrable {h : ℝ} (hh : 0 < h) (t : ℝ) (f g : 𝓢(ℝ, ℂ))
    {b : ℝ → ℂ} (hs : RidgeSymbol b) :
    Integrable (fun qp : ℝ × ℝ => b qp.1 *
      wignerLp h (f.toLp 2) (g.toLp 2) (ray t qp.1 qp.2)) := by
  obtain ⟨hb,m,hm⟩ := hs
  obtain ⟨C,hC⟩ := wigner_ray_weight hh f g m
  have hi := (hm.mul_prod integrable_inv_one_add_sq).const_mul C
  apply hi.mono' (((hb.comp measurable_fst).aestronglyMeasurable).mul
    (wigner_ray_integrable hh f g t).aestronglyMeasurable)
  filter_upwards with qp
  simp only [Pi.mul_apply, Function.comp_apply, norm_mul]
  apply (mul_le_mul_of_nonneg_left (hC t qp.1 qp.2) (norm_nonneg _)).trans
  exact le_of_eq (by ring)

#print axioms wigner_ray_weight
#print axioms ridgeSymbol_of_bounded
#print axioms ray_symbol_integrable
end Wigner.Fock
