module
public import EndpointMatrix
public import EndpointStirling
public import EndpointRelative

@[expose] public section

/-!
# The asymptotic two-mode compression in the Hermite basis
OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of strip.tex 337-363
at 735b4bc4. We retain Account 5's physical modes, shape and polar entries.
-/
noncomputable section
namespace Wigner.Strip.Endpoint
open Real MeasureTheory Filter Topology Wigner.Walk Wigner.Strip.Interior
open Wigner.Fock (hermiteLp hermiteLp_orthonormal disk physicalEntry)

def gapEntry (k n m : ℕ) : ℝ :=
  (if n = m then 1 else 0) - ∫ z in shape k, entry k n m z

theorem gapEntry_physical {k : ℕ} (hc : IsCompact (shape k))
    (hh : 0 < (k:ℝ)⁻¹) (n m : ℕ) :
    inner ℂ (hermiteLp hh m) ((1 - localization hh hc) (hermiteLp hh n)) =
      (gapEntry k n m : ℂ) := by
  change inner ℂ (hermiteLp hh m) (hermiteLp hh n - localization hh hc (hermiteLp hh n)) = _
  rw [inner_sub_right,
      shape_entry, orthonormal_iff_ite.mp (hermiteLp_orthonormal hh)]
  simp [gapEntry, eq_comm]
  split <;> simp

theorem gapEntry_symm (k n m : ℕ) : gapEntry k n m = gapEntry k m n := by
  have he : entry k n m = entry k m n := by
    funext z
    unfold entry physicalEntry
    rw [wigner_swap, Complex.conj_re]
  rw [gapEntry, gapEntry, he]
  simp only [eq_comm (a := n)]

theorem gapEntry_base {k : ℕ} (hk : 1 ≤ k) (hs : (k:ℝ)*amplitude k ≤ 1/16) :
    gapEntry k 0 0 = vacuum k ∧ gapEntry k 0 k = -cross k := by
  have he : 0 ≠ k := by omega
  simp [gapEntry, he, vacuum_identification hk hs, cross_identification hk hs]

theorem endpoint_ratio :
    Tendsto (fun k : ℕ => gapEntry k 0 k ^ 2 / (gapEntry k 0 0 * (k:ℝ)))
      atTop (𝓝 ((√(2*π))⁻¹)) := by
  refine (cross_ratio_of_limits vacuum_relative projection_relative).congr' ?_
  filter_upwards [eventually_ge_atTop 1, small] with k hk hs
  rw [(gapEntry_base hk hs).1, (gapEntry_base hk hs).2, neg_sq]

theorem endpoint_cross :
    Tendsto (fun k : ℕ => |gapEntry k 0 k| /
      ((k:ℝ) * amplitude k * exp (-(k:ℝ)) * √((2*(k:ℝ))^k/k.factorial))) atTop (𝓝 1) := by
  have ht := projection_relative.abs
  rw [abs_one] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 1, small] with k hk hs
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hd := amplitude_pos hk
  rw [(gapEntry_base hk hs).2, abs_neg, cross, abs_mul, abs_of_pos (by positivity :
    0 < (k:ℝ)*√((2*(k:ℝ))^k/k.factorial)), abs_div,
    abs_of_pos (by positivity : 0 < amplitude k * exp (-(k:ℝ)))]
  field_simp

theorem endpoint_high :
    ∀ᶠ k : ℕ in atTop, |gapEntry k k k| ≤ (1 + √(volume.real disk / (2*π))) * √(k:ℝ) := by
  filter_upwards [eventually_ge_atTop 1, small, compact_radius] with k hk hs hc
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have he := endpoint_high_hs hk hc
  simp only [gapEntry, ite_true]
  refine he.trans ?_
  rw [add_mul, one_mul, ← Real.sqrt_mul (by positivity)]
  refine add_le_add (Real.one_le_sqrt.mpr hk') (Real.sqrt_le_sqrt ?_)
  have hl : volume.real (shape k) ≤ volume.real disk :=
    measureReal_mono (shape_sub hk hs) (isCompact_closedBall (0:ℂ) 2).measure_lt_top.ne
  rw [mul_inv_rev, inv_inv]
  exact (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (k:ℝ) * (2*π)⁻¹)).trans_eq (by
    rw [div_eq_mul_inv]; ring)

#print axioms gapEntry_physical
#print axioms endpoint_ratio
#print axioms endpoint_cross
#print axioms endpoint_high
end Wigner.Strip.Endpoint
