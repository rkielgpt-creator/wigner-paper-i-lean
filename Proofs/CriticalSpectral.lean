module
public import CriticalCompression
public import CriticalShift

@[expose] public section

/-! Transfer of the shifted two-mode inequality to a spectral lower bound
for the physical dilations in Theorem 5.6. -/
noncomputable section
namespace Wigner.Strip.Endpoint
open Real MeasureTheory Set Filter Topology Wigner.Fock Wigner.Strip.Interior Wigner.Oval
open scoped Pointwise

theorem critical_shift_spectral :
    ∀ᶠ k : ℕ in atTop, ∃ hk : IsCompact (shape k),
      exp (-(k:ℝ)) < localizationExcess (h := 1) zero_lt_one (hk.smul (√(k:ℝ))) := by
  filter_upwards [eventually_ge_atTop 1, compact_radius, critical_shift_negative]
    with k hk hc hd
  have hkp : (0:ℝ) < k := by exact_mod_cast hk
  have ht : IsCompact (shape k) := hc
  refine ⟨ht, ?_⟩
  rw [localization_dilation_excess (Real.sqrt_pos.mpr hkp) ht]
  by_contra! hbad
  apply hd.not_ge
  apply critical_compression hk ht (inv_pos.mpr hkp)
  simpa only [Real.sq_sqrt hkp.le] using hbad

#print axioms critical_shift_spectral
end Wigner.Strip.Endpoint
