module
public import RealCarrierIndex
public import CarrierMatrix
public import CarrierTaylor
public import HalfplaneNormalization

@[expose] public section

/-!
# Negative squares of the physical carrier kernel on the right half-plane

OUR-ADAPTATION of Ryan Kielhorn's Paper I, Lemma ub:kernel, revised
unbounded.tex 278–343. The explicit Taylor coefficients, real forward
differences, finite-list congruences and their limits are proved in the
preceding modules.
-/
noncomputable section
open scoped ComplexConjugate SchwartzMap
open Flandrin
namespace Wigner.NegativeCorrection

variable {F : ℂ → ℂ} {k : ℕ}
variable {ι : Type*} [Fintype ι]

theorem halfplaneGram_negative_squares (hF : Differentiable ℂ F)
    (hr : ∀ t : ℝ, (F t).im = 0)
    (hk : IndexLE (subgraphForm (fun q : ℝ => (F q).re)) k)
    (x : ℝ) (z : ι → ℂ) (hz : ∀ i, 0 < (z i).re) :
    AtMostNegSquares k (halfplaneGram F x z) := by
  obtain ⟨b, hb, hball⟩ := exists_common_carrier_disk z hz
  change AtMostNegSquares k (fun i j => carrierPolar F x (z i) (conj (z j)))
  refine kernel_negative_squares (c := carrierTaylor F x b) hb
    (fun _ _ => hasSum_carrierTaylor hF x hb) ?_ z hball
  intro N m hm
  have hreal := realGram_negative_squares hF hr hk x hm
  change AtMostNegSquares k (fun i j => carrierKernel F x (m i) (m j)) at hreal
  simpa only [carrierPolar_real] using hreal

/-- Negative eigenvalues are counted with multiplicity for any finite
list of points of positive real part. -/
theorem halfplaneGram_negative_count [DecidableEq ι] (hF : Differentiable ℂ F)
    (hr : ∀ t : ℝ, (F t).im = 0)
    (hk : IndexLE (subgraphForm (fun q : ℝ => (F q).re)) k)
    (x : ℝ) (z : ι → ℂ) (hz : ∀ i, 0 < (z i).re) :
    Fintype.card {i : ι // (halfplaneGram_isHermitian hF hr x z).eigenvalues i < 0} ≤ k :=
  (halfplaneGram_negative_squares hF hr hk x z hz).count (halfplaneGram_isHermitian hF hr x z)

theorem normalizedCarrier_index (hF : Differentiable ℂ F)
    (hr : ∀ t : ℝ, (F t).im = 0)
    (hk : IndexLE (subgraphForm (fun q : ℝ => (F q).re)) k)
    (x : ℝ) (z : ι → ℂ) (hz : ∀ i, 0 < (z i).re) :
    AtMostNegSquares k (fun i j => normalizedCarrier F x (z i) (z j)) :=
  normalizedCarrier_negative_squares x z (halfplaneGram_negative_squares hF hr hk x z hz)

omit [Fintype ι] in
theorem normalizedCarrier_isHermitian (hF : Differentiable ℂ F)
    (hr : ∀ t : ℝ, (F t).im = 0) (x : ℝ) (z : ι → ℂ) :
    (Matrix.of (fun i j => normalizedCarrier F x (z i) (z j))).IsHermitian := by
  ext i j
  exact (normalizedCarrier_swap hF hr x (z j) (z i)).symm

theorem normalizedCarrier_negative_count [DecidableEq ι] (hF : Differentiable ℂ F)
    (hr : ∀ t : ℝ, (F t).im = 0)
    (hk : IndexLE (subgraphForm (fun q : ℝ => (F q).re)) k)
    (x : ℝ) (z : ι → ℂ) (hz : ∀ i, 0 < (z i).re) :
    Fintype.card {i : ι // (normalizedCarrier_isHermitian hF hr x z).eigenvalues i < 0} ≤ k :=
  (normalizedCarrier_index hF hr hk x z hz).count (normalizedCarrier_isHermitian hF hr x z)

#print axioms halfplaneGram_negative_count
#print axioms normalizedCarrier_index
#print axioms normalizedCarrier_negative_count
end Wigner.NegativeCorrection
