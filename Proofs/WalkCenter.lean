module
public import WalkAverage
public import WalkExponential

@[expose] public section

/-!
# Center averages of probe powers and the first walk coefficient

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's proof in walk.tex 87-92 at 5460dd1c.
-/

noncomputable section
namespace Wigner.Walk
open Wigner.Fock Wigner.Strip.Interior MeasureTheory Real

variable {K : Set ℂ}

private theorem center_power_complex_integrable (hk : IsCompact K)
    (hK : volume K = ENNReal.ofReal π) {t : ℝ} (ht : 0 < t) (k : ℕ) :
    Integrable (fun z => inner ℂ (probe (inv_pos.mpr ht) z)
      ((localization (inv_pos.mpr ht) hk ^ k) (probe (inv_pos.mpr ht) z))) (uniformPoint K) := by
  let _ := uniformPoint_prob hK
  let A := localization (inv_pos.mpr ht) hk ^ k
  have hg := continuous_probe (inv_pos.mpr ht)
  have hc := hg.inner (𝕜 := ℂ) (A.continuous.comp hg)
  apply Integrable.of_bound hc.aestronglyMeasurable ‖A‖
  refine ae_of_all _ fun z => (norm_inner_le_norm _ _).trans ?_
  rw [unit_probe, one_mul]
  exact (A.le_opNorm _).trans_eq (by rw [unit_probe, mul_one])

theorem center_power_integrable (hk : IsCompact K) (hK : volume K = ENNReal.ofReal π)
    {t : ℝ} (ht : 0 < t) (k : ℕ) :
    Integrable (fun z => (inner ℂ (probe (inv_pos.mpr ht) z)
      ((localization (inv_pos.mpr ht) hk ^ k) (probe (inv_pos.mpr ht) z))).re) (uniformPoint K) :=
  (center_power_complex_integrable hk hK ht k).re

theorem center_power (hk : IsCompact K) (hK : volume K = ENNReal.ofReal π)
    {t : ℝ} (ht : 0 < t) (k : ℕ) :
    (∫ z, (inner ℂ (probe (inv_pos.mpr ht) z)
      ((localization (inv_pos.mpr ht) hk ^ k) (probe (inv_pos.mpr ht) z))).re ∂uniformPoint K) =
        probeMoment hk k t := by
  rw [probeMoment, dite_eq_left ht]
  exact integral_re (center_power_complex_integrable hk hK ht k)

/-- The actual one-step walk has zero signed area almost surely. -/
theorem first_coefficient_pos (hK : volume K = ENNReal.ofReal π) :
    0 < ∫ z, walkValue 1 z.1 z.2 ∂walkLaw K 1 := by
  let _ := walkLaw_prob hK 1
  exact first_walk_pos measurable_fst measurable_snd (walkLaw_pos K 1) (walkLaw_one K)

#print axioms center_power_integrable
#print axioms center_power
#print axioms first_coefficient_pos
end Wigner.Walk
