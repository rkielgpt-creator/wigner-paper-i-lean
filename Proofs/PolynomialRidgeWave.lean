module
public import PolynomialRidgeCancel
public import ExteriorQuadrature

@[expose] public section

/-! Extend angular cancellation to one arbitrary physical wave and a Schwartz test.
Put the polynomial on the test using a uniform bound for its rotated moments. -/
noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Set Filter Topology Wigner.Strip.Interior Wigner.Oval
open scoped ComplexConjugate SchwartzMap

variable {h : ℝ} (hh : 0 < h) (g : 𝓢(ℝ, ℂ))
    {P : ℝ × ℝ → ℂ} (hm : Measurable P) {B : ℝ} {m : ℕ}
    (hB : ∀ p, ‖P p‖ ≤ B*(1+p.2^2)^m)

include hm hB in
private theorem squared_symbol (t : ℝ) : RidgeSymbol (fun x => (↑(‖P (t,x)‖^2) : ℂ)) := by
  have hmeas : Measurable (fun x => P (t,x)) :=
    hm.comp (measurable_const.prodMk measurable_id)
  have hs : Measurable (fun x => (↑(‖P (t,x)‖^2) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (hmeas.norm.pow_const _)
  refine ⟨hs,2*m+1,?_⟩
  refine (integrable_inv_one_add_sq.const_mul (B^2)).mono'
    (hs.norm.mul (by fun_prop)).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Complex.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity)]
  have hp := pow_le_pow_left₀ (norm_nonneg _) (hB (t,x)) 2
  dsimp only at hp
  rw [mul_pow, ← pow_mul, mul_comm m 2] at hp
  refine (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ ((1+x^2)^(2*m+1))⁻¹)).trans_eq ?_
  rw [pow_succ (1+x^2) (2*m), mul_inv, ← mul_assoc, mul_assoc (B^2), mul_inv_cancel₀ (by positivity), mul_one]

include hm hB in
private theorem transposed_polynomial_test :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ∃ u : WaveSpace,
      (⇑u =ᵐ[volume] fun x => conj (P (t,x)) * rotatedWave hh t g x) ∧ ‖u‖ ≤ C := by
  let W := fun z => wignerLp h (g.toLp 2) (g.toLp 2) z
  let K := fun z : ℂ => B^2 * ((1+‖z‖^2)^(2*m) * ‖W z‖)
  have hi : Integrable K := (wigner_radial_weight_integrable hh g g (2*m)).const_mul _
  refine ⟨√(∫ z, K z),sqrt_nonneg _,?_⟩
  intro t
  let v := rotatedWave hh t g
  let F := fun x => conj (P (t,x)) * v x
  let b := fun x => (↑(‖P (t,x)‖^2) : ℂ)
  have hs : RidgeSymbol b := squared_symbol hm hB t
  have hmeas : Measurable (fun x => P (t,x)) :=
    hm.comp (measurable_const.prodMk measurable_id)
  have hF : MemLp F 2 := by
    apply (memLp_two_iff_integrable_sq_norm
      ((Complex.continuous_conj.measurable.comp hmeas).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable v))).mpr
    refine (rotated_ridge_integrable hh t g g hs).norm.congr ?_
    filter_upwards with x
    change ‖(↑(‖P (t,x)‖^2) : ℂ) * (v x * conj (v x))‖ = ‖conj (P (t,x)) * v x‖^2
    rw [norm_mul, Complex.norm_of_nonneg (sq_nonneg _), norm_mul, norm_mul,
      Complex.norm_conj, Complex.norm_conj, mul_pow, sq ‖v x‖]
  let u := hF.toLp F
  refine ⟨u,hF.coeFn_toLp, Real.le_sqrt_of_sq_le ?_⟩
  have he : (↑(‖u‖^2) : ℂ) = ∫ z, b (lineProjection t z) * W z := by
    simp only [W, wignerLp_schwartz]
    rw [physical_angular_ridge_sq hh t g hs, ← wave_mass, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hF.coeFn_toLp] with x hx
    change (↑(‖hF.toLp F x‖^2) : ℂ) = b x * (‖v x‖:ℂ)^2
    rw [hx]
    simp only [F,b,norm_mul,Complex.norm_conj,mul_pow,Complex.ofReal_mul,Complex.ofReal_pow]
  rw [← Complex.norm_of_nonneg (sq_nonneg ‖u‖), he]
  refine norm_integral_le_of_norm_le hi ?_
  filter_upwards with z
  have hz : |lineProjection t z| ≤ ‖z‖ := by
    simpa [Real.dist_eq, dist_zero_right, lineProjection] using dist_lineProjection_le t z 0
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [sq_abs] at hsq
  have hp := pow_le_pow_left₀ (norm_nonneg _) (hB (t,lineProjection t z)) 2
  dsimp only at hp
  rw [mul_pow, ← pow_mul, mul_comm m 2] at hp
  unfold b K
  rw [norm_mul, Complex.norm_of_nonneg (sq_nonneg _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (hp.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity))) (norm_nonneg _)

include hm hB in
/-- For a Schwartz test in the second slot, the first slot may be any wave.
No boundedness assumption is imposed on the polynomial multiplier itself. -/
theorem polynomial_ridge_wave_cancel
    (hc : ∀ z : ℂ, (∫ t in Ioo (-π) π, P (t,lineProjection t z)) = 0)
    (f : WaveSpace) :
    let L := fun t => ∫ x, P (t,x) *
      (oscillatorRotation hh t f x * conj (oscillatorRotation hh t (g.toLp 2) x))
    IntegrableOn L (Ioo (-π) π) ∧ (∫ t in Ioo (-π) π, L t) = 0 := by
  intro L
  obtain ⟨C,hC,hu⟩ := transposed_polynomial_test hh g hm hB
  choose u hu' huC using hu
  let μ := volume.restrict (Ioo (-π) π)
  let T := fun (v : WaveSpace) t => inner ℂ (u t) (oscillatorRotation hh t v)
  have he (v : WaveSpace) (t : ℝ) : T v t =
      ∫ x, P (t,x) * (oscillatorRotation hh t v x * conj (rotatedWave hh t g x)) := by
    unfold T
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu' t] with x hx
    rw [RCLike.inner_apply, hx, map_mul, starRingEnd_self_apply]
    ring
  have hb (v : WaveSpace) (t : ℝ) : ‖T v t‖ ≤ C * ‖v‖ := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_mul_of_nonneg_right (huC t) (norm_nonneg _)
  obtain ⟨s,hs⟩ := schwartz_sequence f
  let F := fun n => T ((s n).toLp 2)
  have hfun (v : WaveSpace) : T v = fun t => ∫ x, P (t,x) * (oscillatorRotation hh t v x *
      conj (rotatedWave hh t g x)) := funext (he v)
  have hs' (n : ℕ) : Integrable (F n) μ ∧ (∫ t, F n t ∂μ) = 0 := by
    unfold F
    rw [hfun]
    exact polynomial_ridge_cancel hh (s n) g hm hB hc
  have hconv (t : ℝ) : Tendsto (fun n => F n t) atTop (𝓝 (T f t)) :=
    tendsto_const_nhds.inner (((oscillatorRotation hh t).continuous.tendsto f).comp hs)
  have hmeas (n : ℕ) := (hs' n).1.aestronglyMeasurable
  have hlim : ∀ᵐ t ∂μ, Tendsto (fun n => F n t) atTop (𝓝 (T f t)) :=
    Eventually.of_forall hconv
  have hL : L = T f := funext (fun t => (he f t).symm)
  rw [hL]
  constructor
  · exact (integrable_const (μ := μ) (C*‖f‖)).mono'
      (aestronglyMeasurable_of_tendsto_ae atTop hmeas hlim) (Eventually.of_forall (hb f))
  · obtain ⟨D,hD⟩ := hs.norm.bddAbove_range
    have hu (n : ℕ) : ∀ᵐ t ∂μ, ‖F n t‖ ≤ C*D :=
      Eventually.of_forall fun t => (hb _ t).trans
        (mul_le_mul_of_nonneg_left (hD (mem_range_self n)) hC)
    have ht := tendsto_integral_of_dominated_convergence _ hmeas (integrable_const _) hu hlim
    exact tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds
      (Eventually.of_forall (fun n => (hs' n).2))

#print axioms polynomial_ridge_wave_cancel
end Wigner.Fock
