module
public import OvalAffineExcess

@[expose] public section

/-! The change from squared dilations an+b to n+b/a. -/
noncomputable section
namespace Wigner.Oval
open Real Set Filter Topology MeasureTheory Wigner.Fock
open scoped Pointwise

theorem localizationExcess_rescale_progression {K : Set ℂ} (hK : IsCompact K)
    {a b c C : ℝ} (ha : 0 < a)
    (hE : ∀ᶠ n : ℕ in atTop, localizationExcess (h := 1) zero_lt_one
      (hK.smul (√(a*(n:ℝ)+b))) ≤ C*exp (-c*(n:ℝ))) :
    ∀ᶠ n : ℕ in atTop, localizationExcess (h := 1) zero_lt_one
      ((hK.smul (√a)).smul (√((n:ℝ)+b/a))) ≤ C*exp (-c*(n:ℝ)) := by
  filter_upwards [hE] with n hn
  have he : √((n:ℝ)+b/a)*√a = √(a*(n:ℝ)+b) := by
    rw [mul_comm,← Real.sqrt_mul ha.le]
    congr 1
    field_simp [ha.ne']
  simpa only [smul_smul,he] using hn

#print axioms localizationExcess_rescale_progression
end Wigner.Oval
