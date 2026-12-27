module
public import FixedCountCorrelation
@[expose] public section

/-! Angular Fourier inversion of the continuous integrated correlation.
The joint lag integral is localized only in position. -/

noncomputable section
namespace Flandrin.FixedCount.FlatLag
open MeasureTheory Filter Topology Complex FourierTransform Matrix
open scoped ComplexConjugate

variable {n : ℕ}

def angular (h : Vec n → ℂ) (p : Vec n) :=
  (1/(2*(Real.pi:ℂ)))^n * ∫ u : Vec n, exp (-↑(u ⬝ᵥ p) * I) * h u

theorem angular_eq (h : Vec n → ℂ) (p : Vec n) :
    angular h p = (1/(2*(Real.pi:ℂ)))^n *
      𝓕 (fun y : FlatEuclidean n => h y.ofLp) ((2*Real.pi)⁻¹ • WithLp.toLp 2 p) := by
  rw [angular, Real.fourier_eq',
    ← (PiLp.volume_preserving_toLp (Fin n)).integral_comp
      (MeasurableEquiv.toLp 2 (Vec n)).measurableEmbedding]
  apply congrArg (fun z : ℂ => (1/(2*(Real.pi:ℂ)))^n * z)
  apply integral_congr_ae
  filter_upwards with u
  rw [real_inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    WithLp.ofLp_toLp, WithLp.ofLp_toLp, ← mul_assoc,
    show -2 * Real.pi * (2*Real.pi)⁻¹ = -1 by field_simp, neg_one_mul, ofReal_neg, dotProduct_comm p u,smul_eq_mul]

theorem angular_inversion {h : Vec n → ℂ} (hc : Continuous h) (hi : Integrable h volume)
    (ht : Integrable (angular h) volume) (v : Vec n) :
    (∫ p : Vec n, exp (-↑(v ⬝ᵥ p) * I) * angular h p) = h (-v) := by
  let H := fun y : FlatEuclidean n => h y.ofLp
  let u : FlatEuclidean n := WithLp.toLp 2 (-v)
  have hH : Integrable H volume :=
    (PiLp.volume_preserving_ofLp (Fin n)).integrable_comp_of_integrable hi
  have hHc : Continuous H := hc.comp (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ))
  have hft : Integrable (𝓕 H) volume := by
    apply (PiLp.volume_preserving_ofLp (Fin n)).integrable_comp_of_integrable
      (g := fun p : Vec n => 𝓕 H (WithLp.toLp 2 p))
    apply (integrable_comp_smul_iff volume _ (show (2*Real.pi:ℝ)⁻¹ ≠ 0 by positivity)).mp
    apply (ht.const_mul ((1/(2*(Real.pi:ℂ)))^n)⁻¹).congr
    filter_upwards with p
    rw [angular_eq, inv_mul_cancel_left₀ (by
      have hπ : (Real.pi:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
      exact pow_ne_zero _ (div_ne_zero one_ne_zero (mul_ne_zero (by norm_num) hπ)))]
    rfl
  let F : FlatEuclidean n → ℂ := fun y =>
    exp (↑(2 * Real.pi * inner ℝ y u) * I) * 𝓕 H y
  have hInv : (∫ y, F y) = H u := by
    have hv := hH.fourierInv_fourier_eq hft (hHc.continuousAt (x := u))
    rw [Real.fourierInv_eq'] at hv
    exact hv
  have hscale := Measure.integral_comp_inv_smul_of_nonneg volume F
    (show 0 ≤ (2*Real.pi:ℝ) by positivity)
  rw [finrank_euclideanSpace_fin,hInv,Complex.real_smul,
    ← (PiLp.volume_preserving_toLp (Fin n)).integral_comp
      (MeasurableEquiv.toLp 2 (Vec n)).measurableEmbedding] at hscale
  have hp (p : Vec n) :
      2*Real.pi * inner ℝ ((2*Real.pi)⁻¹ • WithLp.toLp 2 p) u = -(v ⬝ᵥ p) := by
    rw [real_inner_smul_left,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul,
      EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
    exact neg_dotProduct _ _
  have hphase (p : Vec n) :
      exp (-↑(v ⬝ᵥ p) * I) * angular h p =
      (1/(2*(Real.pi:ℂ)))^n * F ((2*Real.pi)⁻¹ • WithLp.toLp 2 p) := by
    unfold F
    rw [hp, ofReal_neg, angular_eq, mul_left_comm]
  simp_rw [hphase]
  rw [integral_const_mul, hscale, ← mul_assoc, ofReal_pow, ofReal_mul, ofReal_ofNat,
    ← mul_pow, one_div, inv_mul_cancel₀ (by exact_mod_cast
      (show 2*Real.pi ≠ 0 by positivity)), one_pow, one_mul]

theorem wignerN_angular (f g : FlatSpace n) (q p : Vec n) :
    wignerN f g q p = angular (lag f g q) p := by
  unfold wignerN angular
  apply congrArg (fun z : ℂ => (1/(2*(Real.pi:ℂ)))^n * z)
  apply integral_congr_ae
  filter_upwards with u
  have he : (∑ i, -(I*(u i)*(p i))) = -↑(u ⬝ᵥ p) * I := by
    simp only [dotProduct, ofReal_sum, ofReal_mul,
      ← Finset.sum_neg_distrib,neg_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hp : (fun i => q i + u i/2) = q + (1/2:ℝ) • u := by ext; simp; ring
  have hm : (fun i => q i - u i/2) = q - (1/2:ℝ) • u := by ext; simp; ring
  rw [he,hp,hm,mul_assoc]
  rfl

variable {a : Vec n → ℂ}

theorem angular_correlation (ha : Measurable a) (hi : Integrable a volume)
    (f g : FlatSpace n) (p : Vec n) :
    angular (correlation a f g) p = ∫ q : Vec n, a q * wignerN f g q p := by
  let Z := fun u : Vec n => exp (-↑(u ⬝ᵥ p) * I)
  let C := (1/(2*(Real.pi:ℂ)))^n
  have hZ : Measurable Z := by unfold Z dotProduct; fun_prop
  have hj : Integrable (fun y : Pair n => Z y.2 * (a y.1 * lag f g y.1 y.2))
      (volume.prod volume) := by
    apply (lag_integrable ha hi f g).bdd_mul (c := 1)
      (hZ.comp measurable_snd).aestronglyMeasurable
    filter_upwards with y
    simp [Z, norm_exp]
  calc
    _ = C * ∫ u : Vec n, ∫ q : Vec n, Z u * (a q * lag f g q u) := by
      simp only [angular,correlation,Z,C,integral_const_mul]
    _ = C * ∫ q : Vec n, ∫ u : Vec n, Z u * (a q * lag f g q u) :=
      congrArg (fun z => C*z) (integral_integral_swap
        (f := fun q u => Z u * (a q * lag f g q u)) hj).symm
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with q
      rw [wignerN_angular,angular,mul_left_comm (a q)]
      apply congrArg (fun z => C*z)
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with u
      exact mul_left_comm _ _ _

theorem localized_inversion (ha : Measurable a) (hb : ∀ q, ‖a q‖ ≤ 1)
    (hi : Integrable a volume) (f g : FlatSpace n)
    (hW : Integrable (fun y : Pair n => wignerN f g y.1 y.2) (volume.prod volume))
    (v : Vec n) :
    (∫ q : Vec n, a q * ∫ p : Vec n, exp (-↑(v ⬝ᵥ p) * I) * wignerN f g q p) =
      ∫ q : Vec n, a q * lag f g q (-v) := by
  let Z := fun p : Vec n => exp (-↑(v ⬝ᵥ p) * I)
  have hZ : Measurable Z := by unfold Z dotProduct; fun_prop
  have hA : Integrable (fun y : Pair n => a y.1 * wignerN f g y.1 y.2)
      (volume.prod volume) :=
    hW.bdd_mul (ha.comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall (fun y => hb y.1))
  have hJ : Integrable (fun y : Pair n => Z y.2 * (a y.1 * wignerN f g y.1 y.2))
      (volume.prod volume) := by
    apply hA.bdd_mul (c := 1) (hZ.comp measurable_snd).aestronglyMeasurable
    filter_upwards with y
    simp [Z,norm_exp]
  have hT : Integrable (angular (correlation a f g)) volume := by
    simp_rw [show angular (correlation a f g) = fun p => ∫ q, a q * wignerN f g q p from
      funext (angular_correlation ha hi f g)]
    exact hA.integral_prod_right
  change _ = correlation a f g (-v)
  rw [← angular_inversion (correlation_continuous ha hb f g)
    (correlation_integrable ha hi f g) hT v]
  simp_rw [angular_correlation ha hi f g,← integral_const_mul]
  rw [← integral_integral_swap (f := fun q p => Z p * (a q * wignerN f g q p)) hJ]
  apply integral_congr_ae
  filter_upwards with q
  apply integral_congr_ae
  filter_upwards with p
  exact mul_left_comm _ _ _

#print axioms angular_inversion
#print axioms angular_correlation
#print axioms localized_inversion
end Flandrin.FixedCount.FlatLag
