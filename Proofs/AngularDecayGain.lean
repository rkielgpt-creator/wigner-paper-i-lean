module
public import AngularDecayPolar

@[expose] public section

/-!
Symmetric pointwise gain for the two Hermite indices. The cutoff energy
belongs to the smaller index. A portion of the positive action gap pays
for extending the residual Gaussian majorant down to radius zero.
-/

noncomputable section
namespace Wigner.Strip.Interior
open Set MeasureTheory Real Wigner.Fock

private lemma square_rate (t : ℝ) : exp (-t) ^ 2 = exp (-2 * t) := by
  rw [sq, ← exp_add]
  congr 1
  ring

private lemma square_rate_pow (t : ℝ) (k : ℕ) :
    (exp (-t) ^ k) ^ 2 = exp (-2 * t) ^ k := by
  rw [← pow_mul, Nat.mul_comm, pow_mul, square_rate]

private lemma unsquare_gain {σ d X h Y : ℝ} {k : ℕ} (hd : 0 < d) (hh : 0 < h) (hX : 0 ≤ X)
    (hgain : d * X ^ 2 * exp (-2 * σ) ^ k ≤
      ((π * h) ^ 2)⁻¹ * exp (-2 * Y) * exp (-2 * (σ - critical)) ^ k) :
    √d * X * exp (-σ) ^ k ≤ (π * h)⁻¹ * exp (-Y) * exp (-(σ - critical)) ^ k := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt hd.le, square_rate_pow,
    mul_pow, mul_pow, inv_pow, square_rate, square_rate_pow]
  exact hgain

private lemma reserve {W δ κ : ℝ} (hW : 0 < W) (hd : 0 < δ) (hk : 0 < κ) :
    ∃ η > (0 : ℝ), ∀ S, W ≤ S → δ / 2 + η * S ≤ δ + κ * (S - W) := by
  let v := min κ (δ / (2 * W))
  refine ⟨v, by unfold v; positivity, ?_⟩
  intro S hs
  have hv : v ≤ δ / (2 * W) := min_le_right _ _
  have hvw := (le_div_iff₀ (by positivity : 0 < 2 * W)).mp hv
  have hvs := mul_le_mul_of_nonneg_right (show v ≤ κ from min_le_left _ _) (sub_nonneg.mpr hs)
  linarith

/-- Both orders of indices and every positive h. The radius and threshold
parameters V and W are squared radii. -/
theorem symmetric_cross_gain {V W σ : ℝ} (hV : 0 ≤ V) (hVW : V < W) (hσ : critical < σ) :
    ∃ D δ κ : ℝ, 0 < D ∧ 0 < δ ∧ 0 < κ ∧
      ∀ (n m : ℕ) (h : ℝ) (z : ℂ), 0 < h → 2 * ((min n m : ℕ) * h) ≤ V → W ≤ ‖z‖ ^ 2 →
      D * ‖cross h z n m‖ * exp (-σ) ^ ((n : ℤ) - m).natAbs ≤
        (π * h)⁻¹ * exp (-((cost V (n*h) + cost V (m*h)) / 2 + δ) / h) *
          exp (-(σ - critical)) ^ ((n : ℤ) - m).natAbs * exp (-(κ / h) * ‖z‖ ^ 2) := by
  obtain ⟨d, δ, κ, hd, hδ, hκ, _, _, hg⟩ := angular_gain hV hVW hσ
  obtain ⟨v, hv, hr⟩ := reserve (hV.trans_lt hVW) hδ hκ
  refine ⟨√d, δ / 2, v, by positivity, by positivity, hv, ?_⟩
  intro n m h z hh hcut hz
  have hmain (i j : ℕ) (hij : i ≤ j) (hi : 2 * (i * h) ≤ V) :
      √d * ‖cross h z i j‖ * exp (-σ) ^ (j - i) ≤
        (π * h)⁻¹ * exp (-((cost V (i*h) + cost V (j*h)) / 2 + δ / 2) / h) *
          exp (-(σ - critical)) ^ (j - i) * exp (-(v / h) * ‖z‖ ^ 2) := by
    refine (unsquare_gain hd hh (norm_nonneg _) (hg i j h z hij hh hi hz)).trans ?_
    rw [mul_right_comm _ (exp (-(σ - critical)) ^ (j - i))]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [mul_assoc, ← exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    rw [← neg_div, ← neg_div, div_mul_eq_mul_div, ← add_div]
    apply div_le_div_of_nonneg_right _ hh.le
    linarith [hr _ hz]
  rcases le_total n m with hnm | hmn
  · rw [min_eq_left hnm] at hcut
    rw [show ((n : ℤ) - m).natAbs = m - n by omega]
    exact hmain n m hnm hcut
  · have hswap : ‖cross h z n m‖ = ‖cross h z m n‖ := by
      rw [← wignerLp_basis hh, ← wignerLp_basis hh, wignerLp_swap, Complex.norm_conj]
    rw [min_eq_right hmn] at hcut
    rw [show ((n : ℤ) - m).natAbs = n - m by omega, hswap, add_comm (cost V (n*h))]
    exact hmain m n hmn hcut

#print axioms symmetric_cross_gain

end Wigner.Strip.Interior
