module
public import WalkMean
public import WalkGaussian

@[expose] public section

/-!
# Localization on a coherent probe at an interior point

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's walk.tex 93-98 at d453a6b7. The parity pairing in WignerParity
and the weak integral in WeakAssembly give the normalized Gaussian mass.
-/

noncomputable section
namespace Wigner.Walk
open Wigner.Fock Wigner.Strip.Interior MeasureTheory Real Filter
open scoped Topology

/-- At scale `1/t` the probe expectation is real and equals the normalized
Gaussian mass of the localization set. -/
theorem probe_gaussian {K : Set ℂ} (hk : IsCompact K) (z : ℂ) {t : ℝ} (ht : 0 < t) :
    inner ℂ (probe (inv_pos.mpr ht) z)
      (localization (inv_pos.mpr ht) hk (probe (inv_pos.mpr ht) z)) =
      ((t / π * ∫ w in K, exp (-t * ‖w - z‖ ^ 2) : ℝ) : ℂ) := by
  rw [localization_inner, ← integral_const_mul, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with w
  rw [wignerLp_inner]
  let hh := inv_pos.mpr ht
  change ((π : ℂ) * (↑(t⁻¹) : ℂ))⁻¹ *
    inner ℂ (parity t⁻¹ w (disp t⁻¹ z (hermiteLp hh 0))) (disp t⁻¹ z (hermiteLp hh 0)) = _
  rw [parity_conj, LinearIsometry.inner_map_map, vacuum_parity_inner hh,
    div_inv_eq_mul, show -‖w - z‖ ^ 2 * t = -t * ‖w - z‖ ^ 2 by ring,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_inv, mul_inv_rev, inv_inv,
    div_eq_mul_inv]

/-- At an interior center the localization expectation tends to one. -/
theorem probe_limit {K : Set ℂ} (hk : IsCompact K) {z : ℂ} (hz : z ∈ interior K) :
    Tendsto (fun t : ℝ => if ht : 0 < t then
      (inner ℂ (probe (inv_pos.mpr ht) z)
        (localization (inv_pos.mpr ht) hk (probe (inv_pos.mpr ht) z))).re
      else 0) atTop (𝓝 1) := by
  apply (interior_gaussian hk hz).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [dite_eq_left ht, probe_gaussian hk z ht, Complex.ofReal_re]

#print axioms probe_gaussian
#print axioms probe_limit
end Wigner.Walk
