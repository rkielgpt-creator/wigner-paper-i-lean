module
public import CarrierPolar
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.Deriv.Star

@[expose] public section

/-!
# Disk coverage and normalization of the carrier kernel

OUR-ADAPTATION of Ryan Kielhorn's Paper I, unbounded.tex 324–343.
The Taylor variables are independent until the second argument is conjugated.
-/
noncomputable section
open scoped ComplexConjugate Topology
open Filter Set Matrix Flandrin
namespace Wigner.NegativeCorrection

theorem exists_common_carrier_disk {ι : Type*} [Fintype ι] (z : ι → ℂ)
    (hz : ∀ i, 0 < (z i).re) :
    ∃ b : ℝ, 0 < b ∧ ∀ i, ‖z i - (b : ℂ)‖ < b := by
  classical
  let r (i : ι) := ‖z i‖ ^ 2 / (2 * (z i).re)
  have hnon (i : ι) : 0 ≤ r i := div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (hz i).le)
  let b := 1 + ∑ i, r i
  have hb : 0 < b := by
    unfold b
    linarith [Finset.sum_nonneg (fun i _ => hnon i) (s := Finset.univ)]
  refine ⟨b,hb,fun i => ?_⟩
  have hi : r i < b := by
    have h := Finset.single_le_sum (f := r) (fun j _ => hnon j) (Finset.mem_univ i)
    unfold b
    linarith
  have hi' := (div_lt_iff₀ (show 0 < 2 * (z i).re from mul_pos (by norm_num) (hz i))).mp hi
  rw [Complex.sq_norm, Complex.normSq_apply] at hi'
  have hsq : ‖z i - (b : ℂ)‖ ^ 2 < b ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    nlinarith only [hi']
  nlinarith [norm_nonneg (z i - (b : ℂ))]

theorem entire_real_conj {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hr : ∀ t : ℝ, (F t).im = 0) (z : ℂ) :
    F (conj z) = conj (F z) := by
  have hd : Differentiable ℂ (conj ∘ F ∘ conj) :=
    fun x => differentiableAt_conj_conj_iff.mpr (hF (conj x))
  have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have h0 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.continuousAt.tendsto
      rw [Complex.ofReal_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ht
  have he : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), F (t : ℂ) = (conj ∘ F ∘ conj) (t : ℂ) := by
    refine Eventually.of_forall fun t => ?_
    simp only [Function.comp_apply, Complex.conj_ofReal]
    exact Complex.ext (by simp) (by rw [Complex.conj_im, hr, neg_zero])
  have he' := AnalyticOnNhd.eq_of_frequently_eq (fun w _ => hF.analyticAt w)
    (fun w _ => hd.analyticAt w) (ht.frequently he.frequently)
  simpa using congrFun he' (conj z)

def halfplaneGram (F : ℂ → ℂ) (x : ℝ) {ι : Type*} (z : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => carrierPolar F x (z i) (conj (z j))

theorem halfplaneGram_isHermitian {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hr : ∀ t : ℝ, (F t).im = 0) (x : ℝ) {ι : Type*} (z : ι → ℂ) :
    (halfplaneGram F x z).IsHermitian := by
  apply Matrix.ext
  intro i j
  change conj (carrierPolar F x (z j) (conj (z i))) =
    carrierPolar F x (z i) (conj (z j))
  let q := (x : ℂ) + ((z j - conj (z i)) / 2) * Complex.I
  have hq : conj q = (x : ℂ) + ((z i - conj (z j)) / 2) * Complex.I := by
    dsimp [q]
    simp only [map_add, Complex.conj_ofReal, map_mul, map_div₀, map_sub, Complex.conj_conj,
      map_ofNat, Complex.conj_I]
    ring
  change conj (Complex.exp ((z j + conj (z i)) * F q) / (z j + conj (z i))) = _
  rw [map_div₀, ← Complex.exp_conj, map_mul, ← entire_real_conj hF hr q, hq, map_add,
    Complex.conj_conj, add_comm (conj (z j)) (z i), carrierPolar]

theorem carrier_diagonal {F : ℂ → ℂ} (hr : ∀ t : ℝ, (F t).im = 0)
    (x : ℝ) {z : ℂ} :
    carrierPolar F x z (conj z) =
      ↑(Real.exp (2 * z.re * (F (↑(x - z.im))).re) / (2 * z.re)) := by
  have hsum : z + conj z = ((2 * z.re : ℝ) : ℂ) := by apply Complex.ext <;> simp ; ring
  have harg : (x : ℂ) + ((z - conj z) / 2) * Complex.I = ↑(x - z.im) := by
    apply Complex.ext <;> norm_num [Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im] ; ring
  have hFreal : F (↑(x - z.im)) = (↑(F (↑(x - z.im))).re : ℂ) :=
    Complex.ext rfl ((hr _).trans (Complex.ofReal_im _).symm)
  rw [carrierPolar, hsum, harg, hFreal]
  push_cast
  simp only [Complex.ofReal_re]

theorem carrier_diagonal_pos {F : ℂ → ℂ} (hr : ∀ t : ℝ, (F t).im = 0)
    (x : ℝ) {z : ℂ} (hz : 0 < z.re) :
    0 < (carrierPolar F x z (conj z)).re := by
  rw [carrier_diagonal hr x, Complex.ofReal_re]
  positivity

/-- Divide by the geometric mean of the two positive diagonal entries. -/
def normalizedCarrier (F : ℂ → ℂ) (x : ℝ) (z w : ℂ) : ℂ :=
  carrierPolar F x z (conj w) /
    ↑(Real.sqrt (carrierPolar F x z (conj z)).re *
      Real.sqrt (carrierPolar F x w (conj w)).re)

theorem normalizedCarrier_diagonal {F : ℂ → ℂ} (hr : ∀ t : ℝ, (F t).im = 0)
    (x : ℝ) {z : ℂ} (hz : 0 < z.re) : normalizedCarrier F x z z = 1 := by
  have hp := carrier_diagonal_pos hr x hz
  rw [normalizedCarrier, Real.mul_self_sqrt hp.le]
  have he : carrierPolar F x z (conj z) = ↑(carrierPolar F x z (conj z)).re := by
    rw [carrier_diagonal hr x, Complex.ofReal_re]
  exact div_eq_one_iff_eq (Complex.ofReal_ne_zero.mpr hp.ne') |>.2 he

theorem normalizedCarrier_swap {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hr : ∀ t : ℝ, (F t).im = 0) (x : ℝ) (z w : ℂ) :
    normalizedCarrier F x w z = conj (normalizedCarrier F x z w) := by
  let p : Bool → ℂ := fun i => if i then z else w
  have h := congrFun (congrFun (halfplaneGram_isHermitian hF hr x p) false) true
  have hp : conj (carrierPolar F x z (conj w)) = carrierPolar F x w (conj z) := by
    simpa [Matrix.conjTranspose, Function.swap, halfplaneGram, p, Complex.star_def] using h
  rw [normalizedCarrier, normalizedCarrier, map_div₀, Complex.conj_ofReal, hp, mul_comm]

theorem normalizedCarrier_ne_zero {F : ℂ → ℂ} (hr : ∀ t : ℝ, (F t).im = 0)
    (x : ℝ) {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) :
    normalizedCarrier F x z w ≠ 0 := by
  have hsum : z + conj w ≠ 0 := by
    intro he
    have ha := congrArg Complex.re he
    simp only [Complex.add_re, Complex.conj_re, Complex.zero_re] at ha
    linarith
  apply div_ne_zero (div_ne_zero (Complex.exp_ne_zero _) hsum)
  exact Complex.ofReal_ne_zero.mpr
    (mul_pos (Real.sqrt_pos.mpr (carrier_diagonal_pos hr x hz))
      (Real.sqrt_pos.mpr (carrier_diagonal_pos hr x hw))).ne'

theorem normalizedCarrier_negative_squares {ι : Type*} [Fintype ι] {k : ℕ}
    {F : ℂ → ℂ} (x : ℝ) (z : ι → ℂ) (h : AtMostNegSquares k (halfplaneGram F x z)) :
    AtMostNegSquares k (fun i j => normalizedCarrier F x (z i) (z j)) := by
  let scale (i : ι) := (Real.sqrt (carrierPolar F x (z i) (conj (z i))).re)⁻¹
  have hs := h.diag scale
  convert hs using 1
  funext i j
  simp only [normalizedCarrier, halfplaneGram, Matrix.of_apply, scale, Complex.ofReal_inv,
    Complex.ofReal_mul, div_eq_mul_inv, _root_.mul_inv_rev]
  ac_rfl

#print axioms exists_common_carrier_disk
#print axioms halfplaneGram_isHermitian
#print axioms carrier_diagonal_pos
#print axioms normalizedCarrier_diagonal
#print axioms normalizedCarrier_swap
#print axioms normalizedCarrier_ne_zero
#print axioms normalizedCarrier_negative_squares
end Wigner.NegativeCorrection
