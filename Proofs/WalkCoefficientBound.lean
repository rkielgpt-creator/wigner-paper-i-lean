module
public import WalkGammaDef
public import WalkSeries

@[expose] public section

/-!
# Gamma bound for individual walk coefficients

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's walk.tex 123-127 at bbef314e. We estimate the center average for
each positive scale, then evaluate the remaining half-integral moment.
-/

noncomputable section
namespace Wigner.Walk
open MeasureTheory Real Wigner.Fock Wigner.Strip.Interior

private lemma scaleLaw_rpow {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun t : ℝ => t ^ r) scaleLaw ∧
      (∫ t : ℝ, t ^ r ∂scaleLaw) = Gamma (1 + r) := by
  have hs : 0 < 1 + r := by positivity
  constructor
  · unfold scaleLaw
    rw [integrable_withDensity_iff (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simpa only [ENNReal.toReal_ofReal (exp_pos _).le, add_sub_cancel_left, mul_comm,
      IntegrableOn] using GammaIntegral_convergent hs
  · rw [scaleLaw_integral, Gamma_eq_integral hs, add_sub_cancel_left]

theorem coefficient_gamma {K : Set ℂ} (hk : IsCompact K) (hK : volume K = ENNReal.ofReal π)
    (n k : ℕ) : ‖(n : ℝ)^k * walkCoeff K k‖ ≤ gammaBound n k := by
  let _ := uniformPoint_prob hK
  have hpos : ∀ᵐ t ∂scaleLaw, 0 < t :=
    (ae_restrict_mem measurableSet_Ioi).filter_mono
      (withDensity_absolutelyContinuous _ _).ae_le
  obtain ⟨hi, he⟩ := scaleLaw_rpow (show 0 ≤ (k : ℝ) / 2 by positivity)
  let c := (n : ℝ)^k / ((2 : ℝ)^((k : ℝ)/2) * k.factorial)
  have hw : (n : ℝ)^k * walkCoeff K k =
      ∫ t, ((n : ℝ)^k / k.factorial) * probeMoment hk k t ∂scaleLaw := by
    rw [walkCoeff, ← walk_integral hk hK, integral_const_mul]
    ring
  rw [hw]
  calc
    _ ≤ ∫ t : ℝ, c * t ^ ((k : ℝ) / 2) ∂scaleLaw := by
      apply norm_integral_le_of_norm_le (hi.const_mul c)
      filter_upwards [hpos] with t ht
      rw [← center_power hk hK ht, ← integral_const_mul]
      refine (norm_integral_le_of_norm_le_const (C := ((n : ℝ) * √(t/2))^k / k.factorial)
        (ae_of_all _ fun z => exp_vector_bound (Nat.cast_nonneg n) (unit_probe _ z)
          (walk_norm ht hk hK) k)).trans_eq ?_
      simp only [probReal_univ, mul_one]
      rw [mul_pow, ← rpow_natCast (√(t/2)) k,
        ← rpow_div_two_eq_sqrt _ (by positivity), div_rpow ht.le (by positivity)]
      unfold c
      ring
    _ = gammaBound n k := by
      rw [integral_const_mul, he, gammaBound]
      unfold c
      ring

#print axioms coefficient_gamma

end Wigner.Walk
