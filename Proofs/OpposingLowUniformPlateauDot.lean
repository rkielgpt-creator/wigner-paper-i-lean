module
public import OpposingLowSource
public import Mathlib.Tactic

@[expose] public section

/-! Actual inner-cutoff normalization from Supplement (6.3)--(6.4).
A fixed smooth plateau cutoff is composed with a variable quotient.
At scale zero the cutoff is exactly zero near each nonzero numerator,
not merely convergent; hence all mixed chart jets extend smoothly.
No differentiability through a nonremovable (0,0) point is asserted. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

/-- The single fixed even plateau cutoff used in the frequency split.
No particular bump formula is prescribed by the manuscript. -/
structure LowPlateauDot (ζ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ζ
  one : ∀ x, |x| ≤ 1 → ζ x = 1
  zero : ∀ x, 2 < |x| → ζ x = 0
  even : ∀ x, ζ (-x) = ζ x

def plateauRatioDot (ζ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.2 = 0 then 0 else ζ (p.1 / p.2)

theorem plateauRatio_eq_dot (ζ : ℝ → ℝ) (x y : ℝ) (hy : y ≠ 0) :
    plateauRatioDot ζ (x,y) = ζ (x/y) := by
  simp [plateauRatioDot,hy]

theorem plateauRatio_zero_of_separated_dot {ζ : ℝ → ℝ}
    (hζ : LowPlateauDot ζ) {p : ℝ × ℝ} (hp : 2*|p.2| < |p.1|) :
    plateauRatioDot ζ p = 0 := by
  by_cases hy : p.2 = 0
  · simp [plateauRatioDot,hy]
  · rw [plateauRatioDot,if_neg hy]
    apply hζ.zero
    rw [abs_div]
    exact (lt_div_iff₀ (abs_pos.mpr hy)).2 hp

/-- Both numerator and scale are variables, including at zero scale.
The signed annuli in the physical chart keep the numerator nonzero. -/
theorem plateauRatio_smooth_dot {ζ : ℝ → ℝ} (hζ : LowPlateauDot ζ)
    {p : ℝ × ℝ} (hx : p.1 ≠ 0) :
    ContDiffAt ℝ ∞ (plateauRatioDot ζ) p := by
  by_cases hy : p.2 = 0
  · have hOpen : IsOpen {u : ℝ × ℝ | 2*|u.2| < |u.1|} :=
      isOpen_lt (by fun_prop) (by fun_prop)
    have hp : p ∈ {u : ℝ × ℝ | 2*|u.2| < |u.1|} := by
      change 2*|p.2| < |p.1|
      rw [hy,abs_zero,mul_zero]
      exact abs_pos.mpr hx
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [hOpen.mem_nhds hp] with u hu
    exact plateauRatio_zero_of_separated_dot hζ hu
  · have hd : ContDiffAt ℝ ∞ (fun u : ℝ × ℝ => u.1/u.2) p :=
      contDiffAt_fst.div contDiffAt_snd hy
    apply (hζ.smooth.contDiffAt.comp p hd).congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.eventually_ne hy] with u hu
    simp [plateauRatioDot,hu]

/-- A physical retained factor can be nonzero only within the
appropriate relaxed shell. The exact threshold uses the support
radius two and the plateau radius one, not an artificial sharp split. -/
theorem plateau_complement_nonzero_dot {ζ : ℝ → ℝ} (hζ : LowPlateauDot ζ)
    {x y : ℝ} (hy : 0 < y) (h : 1 - ζ (x/y) ≠ 0) : y < |x| := by
  by_contra hn
  have hx : |x/y| ≤ 1 := by
    rw [abs_div,abs_of_pos hy]
    exact (div_le_iff₀ hy).2 (by simpa using le_of_not_gt hn)
  exact h (by rw [hζ.one _ hx,sub_self])

theorem plateau_factor_nonzero_dot {ζ : ℝ → ℝ} (hζ : LowPlateauDot ζ)
    {x y : ℝ} (hy : 0 < y) (h : ζ (x/y) ≠ 0) : |x| ≤ 2*y := by
  by_contra hn
  apply h
  apply hζ.zero
  rw [abs_div,abs_of_pos hy]
  exact (lt_div_iff₀ hy).2 (lt_of_not_ge hn)

#print axioms plateauRatio_eq_dot
#print axioms plateauRatio_zero_of_separated_dot
#print axioms plateauRatio_smooth_dot
#print axioms plateau_complement_nonzero_dot
#print axioms plateau_factor_nonzero_dot
end Flandrin.OpposingTemporal.Stationary.Low
