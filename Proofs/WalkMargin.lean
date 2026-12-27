module
public import WalkOrder

@[expose] public section

/-!
# Explicit positive margin of each physical walk test

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's walk.tex 152-157 at bbef314e. The spectral bound at small scales
uses the localization norm bound for sets of area π.
-/

noncomputable section
namespace Wigner.Walk
open MeasureTheory Real Wigner.Strip.Interior

/-- Probability of the small scales under the exponential averaging law. -/
theorem scaleLaw_Ioc_one : scaleLaw.real (Set.Ioc 0 1) = 1 - exp (-1) := by
  rw [← integral_indicator_one measurableSet_Ioc, scaleLaw_integral]
  have he : (fun t => exp (-t) * (Set.Ioc (0 : ℝ) 1).indicator 1 t) =
      (Set.Ioc 0 1).indicator (fun t => exp (-t)) := by
    funext t
    by_cases h : t ∈ Set.Ioc (0 : ℝ) 1 <;> simp [h]
  rw [he, integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset Set.Ioc_subset_Ioi_self,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_comp_neg exp,
    integral_exp, neg_zero, exp_zero]

variable {K : Set ℂ}

/-- On scales up to one, the spectral cap improves from one to the
reciprocal of the square root of two. -/
theorem walkTest_margin (hk : IsCompact K) (hK : volume K = ENNReal.ofReal π)
    (hb : ∀ s ∈ allSpectra hk, s ≤ 1) {n : ℕ} (hn : 0 < n) :
    0 < (1 - exp (-1)) * (taylor (2*n^2+1) n - taylor (2*n^2+1) (n / √2)) ∧
      (1 - exp (-1)) * (taylor (2*n^2+1) n - taylor (2*n^2+1) (n / √2)) ≤
        taylor (2*n^2+1) n - geometricTest (walkLaw K) n := by
  constructor
  · exact mul_pos (sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num)))
      (sub_pos.mpr (odd_strictMono (n^2) (div_lt_self (Nat.cast_pos.mpr hn) one_lt_sqrt_two)))
  let u (t : ℝ) := if t ∈ Set.Ioc (0 : ℝ) 1 then 1 / √2 else 1
  have hu (t : ℝ) (ht : 0 < t) (s : ℝ)
      (hs : s ∈ spectrum ℝ (localization (inv_pos.mpr ht) hk)) : s ≤ u t := by
    unfold u
    split
    · next h =>
      refine (Real.le_norm_self s).trans ((spectrum.norm_le_norm_of_mem hs).trans
        ((walk_norm ht hk hK).trans ?_))
      have hle : √(t/2) ≤ √(1/2) := Real.sqrt_le_sqrt
        (div_le_div_of_nonneg_right h.2 (by norm_num))
      rwa [Real.sqrt_div zero_le_one, Real.sqrt_one] at hle
    · exact hb s ⟨t, ht, hs⟩
  let x := taylor (2*n^2+1) n
  let y := taylor (2*n^2+1) (n / √2)
  have he : (fun t => taylor (2*n^2+1) (n*u t)) =
      fun t => x - (Set.Ioc 0 1).indicator (fun _ => x-y) t := by
    funext t
    unfold u
    by_cases h : t ∈ Set.Ioc (0 : ℝ) 1
    · rw [ite_eq_left h, Set.indicator_of_mem h, mul_one_div, sub_sub_cancel]
    · rw [ite_eq_right h, Set.indicator_of_notMem h, mul_one, sub_zero]
  have hi : Integrable ((Set.Ioc (0 : ℝ) 1).indicator (fun _ => x-y)) scaleLaw :=
    (integrable_const _).indicator measurableSet_Ioc
  have hle := walkTest_scale_upper hk hK u hu n (by rw [he]; exact (integrable_const _).sub hi)
  rw [he, integral_sub (integrable_const _) hi, integral_indicator_const _ measurableSet_Ioc,
    scaleLaw_Ioc_one, smul_eq_mul] at hle
  apply le_sub_comm.mp
  simpa [x, y] using hle

/-- Every single test at threshold one is strict under the spectral cap. -/
theorem walkTest_lt (hk : IsCompact K) (hK : volume K = ENNReal.ofReal π)
    (hb : ∀ s ∈ allSpectra hk, s ≤ 1) {n : ℕ} (hn : 0 < n) :
    geometricTest (walkLaw K) n < taylor (2*n^2+1) n := by
  obtain ⟨hp, h⟩ := walkTest_margin hk hK hb hn
  exact sub_pos.mp (hp.trans_le h)

#print axioms scaleLaw_Ioc_one
#print axioms walkTest_margin
#print axioms walkTest_lt

end Wigner.Walk
