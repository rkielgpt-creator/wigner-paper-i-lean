module
public import WignerWeights
public import WignerUniform
public import RidgeSlice

@[expose] public section

/-! Joint integrability of the physical Schwartz Wigner function in every rotated chart. -/
noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Filter Set Topology
open scoped ComplexConjugate SchwartzMap

private theorem power_bound {h : ℝ} (hh : 0 < h) (D : 𝓢(ℝ, ℂ) → 𝓢(ℝ, ℂ))
    (w : ℝ → ℝ → ℝ) {K : ℝ} (hk : 0 ≤ K)
    (step : ∀ (f g : 𝓢(ℝ, ℂ)) (q p : ℝ), |w q p| * ‖wigner h f g q p‖ ≤
      K * (‖wigner h (D f) g q p‖ + ‖wigner h f (D g) q p‖))
    (f g : 𝓢(ℝ, ℂ)) (m : ℕ) :
    ∃ C : ℝ, ∀ q p : ℝ, |w q p|^m * ‖wigner h f g q p‖ ≤ C := by
  induction m generalizing f g with
  | zero =>
    refine ⟨(π*h)⁻¹ * ‖f.toLp 2 (volume : Measure ℝ)‖ * ‖g.toLp 2 (volume : Measure ℝ)‖,?_⟩
    intro q p
    have H := wignerLp_bound hh (f.toLp 2) (g.toLp 2) (coordinate q p)
    rw [wignerLp_schwartz] at H
    simpa [coordinate] using H
  | succ m ih =>
    obtain ⟨a,ha⟩ := ih (D f) g
    obtain ⟨b,hb⟩ := ih f (D g)
    refine ⟨K*(a+b),?_⟩
    intro q p
    rw [pow_succ, mul_assoc]
    apply (mul_le_mul_of_nonneg_left (step f g q p) (by positivity)).trans
    rw [mul_left_comm, mul_add (|w q p|^m)]
    exact mul_le_mul_of_nonneg_left (add_le_add (ha q p) (hb q p)) hk

theorem wigner_position_bound {h : ℝ} (hh : 0 < h) (f g : 𝓢(ℝ, ℂ)) (m : ℕ) :
    ∃ C : ℝ, ∀ q p : ℝ, |q|^m * ‖wigner h f g q p‖ ≤ C := by
  apply power_bound hh timesPosition (fun q _ => q) (show 0 ≤ (1:ℝ)/2 by norm_num) _ f g m
  intro u v q p
  have H := norm_add_le (wigner h (timesPosition u) v q p) (wigner h u (timesPosition v) q p)
  rw [wigner_position hh, norm_mul, norm_mul, Complex.norm_two, Complex.norm_real,
    Real.norm_eq_abs] at H
  linarith

theorem wigner_momentum_bound {h : ℝ} (hh : 0 < h) (f g : 𝓢(ℝ, ℂ)) (m : ℕ) :
    ∃ C : ℝ, ∀ q p : ℝ, |p|^m * ‖wigner h f g q p‖ ≤ C := by
  apply power_bound hh waveDerivative (fun _ p => p) (show 0 ≤ h/2 by positivity) _ f g m
  intro u v q p
  have H := norm_sub_le (wigner h (waveDerivative u) v q p) (wigner h u (waveDerivative v) q p)
  rw [wigner_momentum hh, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_two,
    Complex.norm_of_nonneg pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_div, abs_of_pos (show 0 < π*h by positivity)] at H
  apply le_trans _ (mul_le_mul_of_nonneg_left H (show 0 ≤ h/2 by positivity))
  apply le_of_eq
  have := pi_pos
  field_simp

theorem ray_sq (t q p : ℝ) :
    (ray t q p).re^2 + (ray t q p).im^2 = q^2+p^2 := by
  have he : ‖ray t q p‖^2 = ‖coordinate q p‖^2 := by
    simp [ray]
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at he
  simpa [sq, coordinate] using he

private theorem decay_weight (t q p : ℝ) :
    (1+q^2)*(1+p^2) ≤ 3*(1+|(ray t q p).re|^4+|(ray t q p).im|^4) := by
  apply le_trans (b := (1+(q^2+p^2))^2)
  · nlinarith only [sq_nonneg q, sq_nonneg p, sq_nonneg (q^2), sq_nonneg (p^2),
      mul_nonneg (sq_nonneg q) (sq_nonneg p)]
  rw [← ray_sq t, show (4:ℕ) = 2*2 by norm_num, pow_mul (|_|), pow_mul (|_|), sq_abs, sq_abs]
  nlinarith only [sq_nonneg (1-(ray t q p).re^2), sq_nonneg (1-(ray t q p).im^2),
    sq_nonneg ((ray t q p).re^2-(ray t q p).im^2)]

theorem wigner_ray_integrable {h : ℝ} (hh : 0 < h) (f g : 𝓢(ℝ, ℂ)) (t : ℝ) :
    Integrable (fun qp : ℝ × ℝ => wignerLp h (f.toLp 2) (g.toLp 2) (ray t qp.1 qp.2)) := by
  obtain ⟨a,ha⟩ := wigner_position_bound hh f g 0
  obtain ⟨b,hb⟩ := wigner_position_bound hh f g 4
  obtain ⟨c,hc⟩ := wigner_momentum_bound hh f g 4
  have hi := (integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq).const_mul (3*(a+b+c))
  have ht : Continuous (fun qp : ℝ × ℝ => ray t qp.1 qp.2) := by
    unfold ray coordinate
    fun_prop
  apply hi.mono' ((wignerLp_continuous hh _ _).comp ht).aestronglyMeasurable
  filter_upwards with qp
  obtain ⟨q,p⟩ := qp
  simp only [Function.comp_apply, wignerLp_schwartz]
  rw [← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  let x := (ray t q p).re
  let y := (ray t q p).im
  apply (mul_le_mul_of_nonneg_right (decay_weight t q p) (norm_nonneg _)).trans
  rw [mul_assoc, add_mul, add_mul, one_mul]
  have h₀ := ha x y
  rw [pow_zero, one_mul] at h₀
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₀ (hb x y)) (hc x y)) (by norm_num)

#print axioms wigner_position_bound
#print axioms wigner_momentum_bound
#print axioms wigner_ray_integrable
end Wigner.Fock
