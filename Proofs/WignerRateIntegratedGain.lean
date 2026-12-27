module
public import RateMargin
public import AngularDecayIntegral

@[expose] public section

/-!
Paper I, Theorem 5.6, p. 31: integrate the clipped Mehler estimate.
Adaptation of the checked AngularDecayGain and AngularDecayIntegral
methods (Account 5), using the actual RateMargin / RateAngular estimates
at the alignment pin 4ab120ae. The lower width v is selected before the
physical chart; both diagonal actions are clipped for the final comparison.
The reserve pays for extending the radial Gaussian to radius zero.
-/
noncomputable section
namespace Wigner.Strip.Interior
open Set MeasureTheory Real Filter Wigner.Fock

/-- The actual cost from HermiteAllModes, clipped at the proposed exponent. -/
def clippedCost (U g a : ℝ) : ℝ := min (cost U a) g

private lemma rateSquare (t : ℝ) : exp (-t) ^ 2 = exp (-2 * t) := by
  rw [sq, ← exp_add]
  congr 1
  ring

private lemma rateSquare_pow (t : ℝ) (k : ℕ) :
    (exp (-t) ^ k) ^ 2 = exp (-2 * t) ^ k := by
  rw [← pow_mul, Nat.mul_comm, pow_mul, rateSquare]

private lemma rateUnsquare {σ v d X h Y : ℝ} {k : ℕ} (hd : 0 < d) (hh : 0 < h) (hX : 0 ≤ X)
    (hgain : d * X ^ 2 * exp (-2 * σ) ^ k ≤
      ((π * h) ^ 2)⁻¹ * exp (-2 * Y) * exp (-2 * (σ - v)) ^ k) :
    √d * X * exp (-σ) ^ k ≤ (π * h)⁻¹ * exp (-Y) * exp (-(σ - v)) ^ k := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt hd.le, rateSquare_pow,
    mul_pow, mul_pow, inv_pow, rateSquare, rateSquare_pow]
  exact hgain

private lemma rateReserve {W δ κ : ℝ} (hW : 0 < W) (hd : 0 < δ) (hk : 0 < κ) :
    ∃ η > (0 : ℝ), ∀ S, W ≤ S → δ / 2 + η * S ≤ δ + κ * (S - W) := by
  let v := min κ (δ / (2 * W))
  refine ⟨v, by unfold v; positivity, ?_⟩
  intro S hs
  have hv : v ≤ δ / (2 * W) := min_le_right _ _
  have hvw := (le_div_iff₀ (by positivity : 0 < 2 * W)).mp hv
  have hvs := mul_le_mul_of_nonneg_right (show v ≤ κ from min_le_left _ _) (sub_nonneg.mpr hs)
  linarith


/-- The pointwise angular bound with both orders of indices. Half of the
uniform positive excess is reserved for radial integration. -/
theorem rate_symmetric_cross_gain {U V W v σ g : ℝ}
    (hv : 0 < v) (hvc : v < critical) (hσ : v < σ)
    (hU : 0 < U) (hu : U < V) (hw : V < W)
    (hg : g ≤ V * Wigner.Fock.Rate.gamma v) :
    ∃ D δ κ : ℝ, 0 < D ∧ 0 < δ ∧ 0 < κ ∧
      ∀ (n m : ℕ) (h : ℝ) (z : ℂ), 0 < h →
      2 * ((min n m : ℕ) * h) ≤ U → W ≤ ‖z‖ ^ 2 →
      D * ‖cross h z n m‖ * exp (-σ) ^ ((n : ℤ) - m).natAbs ≤
        (π * h)⁻¹ * exp (-((clippedCost U g (n*h) + clippedCost U g (m*h)) / 2 + δ) / h) *
          exp (-(σ-v)) ^ ((n : ℤ) - m).natAbs * exp (-(κ/h) * ‖z‖^2) := by
  obtain ⟨d,δ,κ,hd,hδ,hκ,_,_,H⟩ :=
    Wigner.Fock.Rate.angular_gain_clipped hv hvc hσ hU hu hw hg
  obtain ⟨η,hη,hr⟩ := rateReserve ((hU.trans hu).trans hw) hδ hκ
  refine ⟨√d,δ/2,η,by positivity,by positivity,hη,?_⟩
  intro n m h z hh hcut hz
  have hmain (i j : ℕ) (hij : i ≤ j) (hi : 2*(i*h) ≤ U) :
      √d * ‖cross h z i j‖ * exp (-σ) ^ (j-i) ≤
        (π*h)⁻¹ * exp (-((clippedCost U g (i*h) + clippedCost U g (j*h))/2 + δ/2)/h) *
          exp (-(σ-v)) ^ (j-i) * exp (-(η/h)*‖z‖^2) := by
    refine (rateUnsquare hd hh (norm_nonneg _) (H i j h z hij hh hi hz)).trans ?_
    rw [mul_right_comm _ (exp (-(σ-v)) ^ (j-i))]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [mul_assoc, ← exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    rw [← neg_div, ← neg_div, div_mul_eq_mul_div, ← add_div]
    apply div_le_div_of_nonneg_right _ hh.le
    simp only [clippedCost]
    linarith only [hr _ hz, min_le_left (cost U (j*h)) g]
  rcases le_total n m with hnm | hmn
  · rw [min_eq_left hnm] at hcut
    rw [show ((n : ℤ)-m).natAbs=m-n by omega]
    exact hmain n m hnm hcut
  · have hswap : ‖cross h z n m‖=‖cross h z m n‖ := by
      rw [←wignerLp_basis hh,←wignerLp_basis hh,wignerLp_swap,Complex.norm_conj]
    rw [min_eq_right hmn] at hcut
    rw [show ((n : ℤ)-m).natAbs=n-m by omega,hswap,add_comm (clippedCost U g (n*h))]
    exact hmain m n hmn hcut

variable {W σ h D L ρ : ℝ} {f : ℂ → ℂ}

private lemma rate_coeff_decay_power (j : ℤ) :
    exp (-σ * |(j : ℝ)|) = exp (-σ) ^ j.natAbs := by
  rw [← Real.exp_natCast_mul, Nat.cast_natAbs, Int.cast_abs, mul_comm]

private theorem rate_density_estimate {n m : ℕ} {P κ : ℝ}
    (hh : 0 < h) (hd : 0 < D) (hL : 0 ≤ L) (hp : 0 ≤ P) (hr : 0 < ρ)
    (hz : ∀ z : ℂ, ‖z‖ ^ 2 < W → f z = 0)
    (ha : ∀ r : ℝ, ∀ j : ℤ, ‖angularCoeff f r j‖ ≤ L * exp (-σ * |(j : ℝ)|))
    (hg : W ≤ ρ ^ 2 →
      D * ‖cross h ρ n m‖ * exp (-σ) ^ ((n : ℤ) - m).natAbs ≤
        (π * h)⁻¹ * P * exp (-(κ / h) * ρ ^ 2)) :
    ‖modeDensity f h n m ρ‖ ≤
      L * P / (D * (π * h)) * (2 * π * ρ * exp (-(κ / h) * ρ ^ 2)) := by
  rcases lt_or_ge (ρ ^ 2) W with hlt | hge
  · rw [modeDensity, angularCoeff_zero_of_disk hz hlt, zero_mul, mul_zero, norm_zero]
    positivity
  have hc := ha ρ ((n : ℤ) - m)
  rw [rate_coeff_decay_power] at hc
  have hnorm : ‖2 * (π : ℂ) * ρ‖ = 2 * π * ρ := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg pi_pos.le, Real.norm_of_nonneg hr.le]
  rw [modeDensity, norm_mul, hnorm, norm_mul]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hc (norm_nonneg _)) (by positivity)).trans ?_
  have he := mul_le_mul_of_nonneg_left (hg hge)
    (show 0 ≤ 2 * π * ρ * L / D by positivity)
  convert he using 1 <;> field_simp


/-- Exact integral of the angular/radial majorant against the real polar
Jacobian. All constants are independent of h, indices, and correction
symbol. This is the clipped version of the matrix estimate of p. 31. -/
theorem rate_angular_matrix_gain {U V W v σ g : ℝ}
    (hv : 0 < v) (hvc : v < critical) (hσ : v < σ)
    (hU : 0 < U) (hu : U < V) (hw : V < W)
    (hg : g ≤ V * Wigner.Fock.Rate.gamma v) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ {w : ℝ × ℝ → ℂ} {M L : ℝ} (hw : Measurable w) (hM : ∀ p, ‖w p‖ ≤ M),
      (∀ z : ℂ, ‖z‖ ^ 2 < W → ridgeAverage w z = 0) →
      (∀ ρ : ℝ, ∀ j : ℤ, ‖angularCoeff (ridgeAverage w) ρ j‖ ≤ L * exp (-σ * |(j : ℝ)|)) →
      ∀ (n m : ℕ) {h : ℝ} (hh : 0 < h), 2 * ((min n m : ℕ) * h) ≤ U →
      ‖inner ℂ (hermiteLp hh m) (averageOp hw hM hh (hermiteLp hh n))‖ ≤
        C * L * exp (-((clippedCost U g (n*h) + clippedCost U g (m*h)) / 2 + δ) / h) *
          exp (-(σ-v)) ^ ((n : ℤ) - m).natAbs := by
  obtain ⟨D,δ,κ,hD,hδ,hκ,H⟩ := rate_symmetric_cross_gain hv hvc hσ hU hu hw hg
  refine ⟨(D*κ)⁻¹,δ,by positivity,hδ,?_⟩
  intro w M L hw hM hz ha n m h hh hcut
  have hL : 0 ≤ L := by simpa using (norm_nonneg _).trans (ha 0 0)
  let P := exp (-((clippedCost U g (n*h) + clippedCost U g (m*h))/2+δ)/h) *
    exp (-(σ-v)) ^ ((n : ℤ)-m).natAbs
  have hP : 0 ≤ P := by unfold P; positivity
  let G (r : ℝ) := 2*π*r*exp (-(κ/h)*r^2)
  have hG : (∫ r in Ioi (0:ℝ),G r)=π*(κ/h)⁻¹ := by
    simpa [G] using radial_moment (show 0 < κ/h by positivity) 0
  have hi : IntegrableOn G (Ioi 0) := Integrable.of_integral_ne_zero (by rw [hG]; positivity)
  rw [averageOp_angular hw hM hh n m]
  refine (norm_integral_le_of_norm_le (hi.const_mul (L*P/(D*(π*h)))) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
    apply rate_density_estimate hh hD hL hP hr hz ha
    intro hW
    have hn : ‖(r : ℂ)‖ ^ 2 = r^2 := by rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
    have ht := H n m h (r:ℂ) hh hcut (by rwa [hn])
    rw [hn,mul_assoc (π*h)⁻¹] at ht
    exact ht
  · rw [integral_const_mul,hG]
    unfold P
    field_simp

#print axioms rate_symmetric_cross_gain
#print axioms rate_angular_matrix_gain
end Wigner.Strip.Interior
