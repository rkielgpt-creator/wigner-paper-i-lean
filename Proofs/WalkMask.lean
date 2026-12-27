module
public import WalkMoyal
public import WalkBessel
public import WalkColumns

@[expose] public section

/-!
# Compactness and the operator bound on the actual indicator mask

OUR-ADAPTATION by Ryan Kielhorn's Lean team for setup.tex 13-18 and
walk.tex 52-56 at d453a6b7. The Bessel estimate on matrix elements
gives the required inequality without the full kernel isometry.
-/

noncomputable section
namespace Wigner.Walk
open Wigner.Fock Wigner.Strip.Interior Real MeasureTheory

theorem mask_rectangles {h : ℝ} (hh : 0 < h) {K : Set ℂ} (hk : IsCompact K)
    (s t : Finset ℕ) :
    ∑ i ∈ s, ∑ j ∈ t, ‖inner ℂ (hermiteLp hh j)
      (localization hh hk (hermiteLp hh i))‖ ^ 2 ≤ (2 * π * h)⁻¹ * volume.real K := by
  let x := indicatorConstLp (μ := volume) 2 hk.measurableSet hk.measure_lt_top.ne (1 : ℂ)
  have hn : ‖x‖ ^ 2 = volume.real K := by
    unfold x
    rw [norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul,
      ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow, Real.sq_sqrt measureReal_nonneg]
  have he (i : ℕ × ℕ) : inner ℂ x (matrixLp hh i) =
      inner ℂ (hermiteLp hh i.2) (localization hh hk (hermiteLp hh i.1)) := by
    rw [localization_inner, L2.inner_indicatorConstLp_eq_setIntegral_inner]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (matrixWave_memLp hh i).coeFn_toLp] with z hz
    rw [matrixLp, hz, RCLike.inner_apply, map_one, mul_one]
    rfl
  have hB := scaled_bessel (c := (2 * π * h)⁻¹) (by positivity)
    (matrixLp hh) (matrix_inner hh) x (s ×ˢ t)
  simp only [Finset.sum_product, he, hn] at hB
  exact hB

theorem mask_compact_norm {h : ℝ} (hh : 0 < h) {K : Set ℂ} (hk : IsCompact K) :
    IsCompactOperator (localization hh hk) ∧
      ‖localization hh hk‖ ≤ √((2 * π * h)⁻¹ * volume.real K) :=
  localization_of_rectangles hh hk (mask_rectangles hh hk)

theorem walk_norm {t : ℝ} (ht : 0 < t) {K : Set ℂ} (hk : IsCompact K)
    (hK : volume K = ENNReal.ofReal π) :
    ‖localization (inv_pos.mpr ht) hk‖ ≤ √(t/2) := by
  refine (mask_compact_norm (inv_pos.mpr ht) hk).2.trans_eq ?_
  rw [Measure.real, hK, ENNReal.toReal_ofReal pi_pos.le]
  congr 1
  field_simp

#print axioms mask_rectangles
#print axioms mask_compact_norm
#print axioms walk_norm
end Wigner.Walk
