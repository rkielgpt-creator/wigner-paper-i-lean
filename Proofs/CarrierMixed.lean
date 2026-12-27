module
public import CarrierDiagonal
public import CarrierPhysical
public import CarrierMixedDensity

@[expose] public section

/-!
Integral mass and real coordinate formulas for the mixed packet density
of Lemma 3.4. Integrability follows from the Schwartz representatives.
-/
noncomputable section
namespace Wigner.NegativeCorrection
open Real MeasureTheory Set Wigner.Fock
open scoped SchwartzMap

private theorem complex_integral_coordinates {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g : ℂ → E} (hg : Integrable g) :
    (∫ z : ℂ, g z) = ∫ q : ℝ, ∫ p : ℝ, g (Complex.mk q p) := by
  have mp := Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd
  have hi : Integrable (fun p : ℝ × ℝ => g (Complex.mk p.1 p.2)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    simpa only [Function.comp_def,Complex.measurableEquivRealProd_symm_apply] using
      mp.integrable_comp_of_integrable hg
  rw [← mp.integral_comp' g,Measure.volume_eq_prod]
  simp only [Complex.measurableEquivRealProd_symm_apply]
  exact integral_prod _ hi

private theorem packet_gaussian_mass {u : ℝ} (hu : 0 < u) (x : ℝ) :
    (∫ t : ℝ, exp (-(u^2)*(t-x)^2)) = √π/u := by
  rw [integral_sub_right_eq_self (fun t : ℝ => exp (-(u^2)*t^2)) x,
    integral_gaussian,sqrt_div pi_pos.le,sqrt_sq hu.le]

/-- Exact L¹ norm, uniform in both centers and both modulation frequencies. -/
theorem modPacket_mass {σ : ℝ} (hσ : 0 < σ) (x m y n : ℝ) :
    (∫ z : ℂ, ‖wignerLp 1 ((modPacket σ x m).toLp 2) ((modPacket σ y n).toLp 2) z‖) = 1 := by
  have hi := (plane_wigner_integrable one_pos (modPacket σ x m) (modPacket σ y n)).norm
  rw [complex_integral_coordinates hi]
  have he (q p : ℝ) : π⁻¹ * exp (-((q-(x+y)/2)^2/σ^2) - σ^2*(p-(m+n)/2)^2) =
      π⁻¹ * exp (-((σ⁻¹)^2)*(q-(x+y)/2)^2) * exp (-(σ^2)*(p-(m+n)/2)^2) := by
    rw [mul_assoc,← exp_add, inv_pow]
    congr 2
    ring
  simp_rw [modPacket_wigner_norm hσ,he,integral_const_mul,
    packet_gaussian_mass hσ]
  rw [integral_mul_const,integral_const_mul,packet_gaussian_mass (inv_pos.mpr hσ)]
  have hp := pi_pos
  field_simp
  rw [sq_sqrt hp.le]

/-- Real coordinates in the open subgraph for Schwartz waves. -/
theorem subgraphForm_coordinates {f : ℝ → ℝ} (hf : Measurable f) (u v : 𝓢(ℝ,ℂ)) :
    subgraphForm f u v =
      ∫ q : ℝ, ∫ p in Iio (f q), wignerLp 1 (u.toLp 2) (v.toLp 2) (Complex.mk q p) := by
  let S := {z : ℂ | z.im < f z.re}
  have hm : MeasurableSet S := measurableSet_lt Complex.continuous_im.measurable
    (hf.comp Complex.continuous_re.measurable)
  have hg := (plane_wigner_integrable one_pos u v).indicator hm
  rw [subgraphForm_apply,← integral_indicator hm,complex_integral_coordinates hg]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  dsimp only
  rw [← integral_indicator measurableSet_Iio]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [S,Set.indicator,Set.mem_ofPred_eq,Set.mem_Iio]

#print axioms modPacket_mass
#print axioms subgraphForm_coordinates
end Wigner.NegativeCorrection
end

/-!
The packet estimates for the finite-index correction in Lemma 3.4.
The position and momentum midpoints in the density enter separately.
-/
noncomputable section
namespace Wigner.NegativeCorrection
open MeasureTheory Real Set Filter Wigner.Fock
open scoped SchwartzMap

/-- For any pair of packets the integral over a subgraph has modulus at most one. -/
theorem modPacket_le_one (f : ℝ → ℝ) {σ : ℝ} (hσ : 0 < σ) (x m y n : ℝ) :
    ‖subgraphForm f (modPacket σ x m) (modPacket σ y n)‖ ≤ 1 := by
  rw [subgraphForm_apply]
  refine le_trans ?_ (modPacket_mass hσ x m y n).le
  have hi := (plane_wigner_integrable one_pos (modPacket σ x m) (modPacket σ y n)).norm
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_le_integral hi (ae_of_all _ fun _ => norm_nonneg _))

/-- Same-center pairing with the canonical representatives. -/
theorem modPacket_pair {f : ℝ → ℝ} (hf : Continuous f) {σ : ℝ} (hσ : 0 < σ)
    (M x l : ℝ) :
    subgraphForm f (modPacket σ x (l+M)) (modPacket σ x (l-M)) = pairingG f σ M x l := by
  rw [subgraphForm_apply,modPacket_toLp,modPacket_toLp]
  exact physical_centered_pair hf hσ M x l

theorem modPacket_diagonal {f : ℝ → ℝ} (hf : Continuous f) {σ : ℝ} (hσ : 0 < σ)
    (x m : ℝ) :
    subgraphForm f (modPacket σ x m) (modPacket σ x m) = pairingG f σ 0 x m := by
  simpa only [add_zero,sub_zero] using modPacket_pair hf hσ 0 x m

/-- The lower bound M/4 on the momentum midpoint leaves M/8 of separation
on the central interval. This costs a factor four in the exponent relative
to the diagonal bound. -/
theorem modPacket_tail {f : ℝ → ℝ} (hf : Measurable f) {a M x m y n : ℝ}
    (ha : 0 < a) (hM : 0 < M) (hx : |(x+y)/2| ≤ 2*a) (hm : M/4 ≤ (m+n)/2)
    (hbound : ∀ q : ℝ, |q| ≤ 3*a → |f q| ≤ M/8) :
    ‖subgraphForm f (modPacket (√(a/M)) x m) (modPacket (√(a/M)) y n)‖ ≤
       4 * exp (-(1/128)*a*M) := by
  have hs := div_pos ha hM
  rw [subgraphForm_coordinates hf]
  convert subgraph_gaussian_tail (δ:=1/8) ha hM (sqrt_pos.mpr hs) (sq_sqrt hs.le)
    hx (by norm_num) (show M/8 + (1/8)*M ≤ (m+n)/2 by linarith only [hm]) hbound
    (fun q p _ => (modPacket_wigner_norm (sqrt_pos.mpr hs) x m y n q p).le) using 1
  norm_num

theorem modPacket_mixed_estimates {f : ℝ → ℝ} (hf : Measurable f)
    {a M x l y : ℝ} (ha : 0 < a) (hM : 0 < M)
    (hbound : ∀ q : ℝ, |q| ≤ 3*a → |f q| ≤ M/8)
    (hx : |x| ≤ 2*a) (hl : |l| ≤ M/2) (hy : y ∈ Icc (-a) a) :
    ‖subgraphForm f (modPacket (√(a/M)) x (l+M)) (modPacket (√(a/M)) y 0)‖ ≤
      4 * exp (-(1/128)*a*M) ∧
    ‖subgraphForm f (modPacket (√(a/M)) x (l-M)) (modPacket (√(a/M)) y 0)‖ ≤ 1 := by
  refine ⟨modPacket_tail hf ha hM ?_ ?_ hbound,
    modPacket_le_one f (sqrt_pos.mpr (div_pos ha hM)) _ _ _ _⟩
  · exact abs_le.mpr ⟨by linarith only [(abs_le.mp hx).1,hy.1,ha],
      by linarith only [(abs_le.mp hx).2,hy.2,ha]⟩
  · linarith only [(abs_le.mp hl).1]

/-- The mixed estimates hold eventually for each fixed a. The constants
in the conclusion are independent of f and of the position of the
unmodulated packet in the supporting interval. -/
theorem modPacket_mixed_decay {f : ℝ → ℝ} (hf : Continuous f) :
    ∀ᶠ a : ℝ in atTop, ∀ᶠ M : ℝ in atTop, ∀ x l : ℝ, |x| ≤ 2*a → |l| ≤ M/2 →
      ∀ y ∈ Icc (-a) a,
      ‖subgraphForm f (modPacket (√(a/M)) x (l+M)) (modPacket (√(a/M)) y 0)‖ ≤
        4 * exp (-(1/128)*a*M) ∧
      ‖subgraphForm f (modPacket (√(a/M)) x (l-M)) (modPacket (√(a/M)) y 0)‖ ≤ 1 := by
  filter_upwards [eventually_gt_atTop 0] with a ha
  obtain ⟨K,hK⟩ := (isCompact_Icc (a:=-(3*a)) (b:=3*a)).bddAbove_image hf.abs.continuousOn
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (8*K)] with M hM hk
  intro x l hx hl y hy
  refine modPacket_mixed_estimates hf.measurable ha hM ?_ hx hl hy
  intro q hq
  have hh : |f q| ≤ K := hK ⟨q,abs_le.mp hq,rfl⟩
  linarith only [hh,hk]

#print axioms modPacket_le_one
#print axioms modPacket_pair
#print axioms modPacket_diagonal
#print axioms modPacket_tail
#print axioms modPacket_mixed_estimates
#print axioms modPacket_mixed_decay
end Wigner.NegativeCorrection
