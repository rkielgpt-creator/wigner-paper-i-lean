module
public import WignerOpposingTubeDetuningScaleGuardDot
public import WignerOpposingTubeNonstatPhysicalBaseDot
@[expose] public section

/-! Universal zero of the genuine positive-coordinate extended
angular base on the discarded inner detuning scale.  This is
separate from the elementary SOURCE048 cutoff guard so the
critical branch can use that guard without importing the
nonstationary analytic chain. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set MeasureTheory
open Flandrin.OpposingTemporal.Stationary.Low (LowPlateauDot)
open scoped ContDiff Topology Interval

theorem tubeNonstatBase_eq_zero_of_Reta_le_one
    (high : Bool) (e L Q : ℝ) (j : ℕ) (χ : ℝ → ℂ)
    {ζ : ℝ → ℝ} (FreqMid : ℝ → ℝ) (D E : ℝ × ℝ → ℝ)
    {G R q η g : ℝ}
    (hζ : LowPlateauDot ζ) (hL : 0 < L)
    (hR : 0 < R) (hη : 0 < η) (hRη : R*η ≤ 1)
    (hg : |g| ≤ G) (hcap : 4*Real.sqrt (shearB e)*G ≤ L) :
    tubeNonstatBase high e L Q j χ ζ FreqMid D E (1/R) q η g = 0 := by
  classical
  funext y
  by_cases hy : y ∈ tubeNonstatPositive
  · have hz : 0 < y.1.2.1 := hy.1
    change (if y ∈ tubeNonstatPositive then
      tubeNonstatRaw high e L Q j χ ζ FreqMid D E (1/R) q η g y else 0) = 0
    rw [ite_eq_left hy]
    change tubeFixedDressedAmplitude high e L Q j χ ζ FreqMid D E (fun _ => 1)
      (1/R) q η g (tubeFreeEnergyAngle y.1.2.1 y.1.2.2 y.1.1 y.2) = 0
    exact tubeFixedDressedAmplitude_zero_of_Reta_le_one high e L Q j χ FreqMid D E
      (fun _ => 1) hζ hL hR hη hRη hg hcap hz
  · simp [tubeNonstatBase, hy]

/-- The closed support of the real physical base is empty unless
the strict retained scale is satisfied, so the actual support
guard may be discharged before choosing the packet family. -/
theorem tubeNonstatBase_Reta_gt_one_of_tsupport
    (high : Bool) (e L Q : ℝ) (j : ℕ) (χ : ℝ → ℂ)
    {ζ : ℝ → ℝ} (FreqMid : ℝ → ℝ) (D E : ℝ × ℝ → ℝ)
    {G R q η g : ℝ}
    (hζ : LowPlateauDot ζ) (hL : 0 < L)
    (hR : 0 < R) (hη : 0 < η) (hg : |g| ≤ G)
    (hcap : 4*Real.sqrt (shearB e)*G ≤ L)
    {y : TubeNonstatFreeCoord × ℝ}
    (hy : y ∈ tsupport (tubeNonstatBase high e L Q j χ ζ FreqMid D E (1/R) q η g)) :
    1 < R*η := by
  by_contra hn
  have hz := tubeNonstatBase_eq_zero_of_Reta_le_one high e L Q j χ FreqMid D E
    (q := q) hζ hL hR hη (le_of_not_gt hn) hg hcap
  have hempty : y ∈ (∅ : Set (TubeNonstatFreeCoord × ℝ)) := by
    simpa only [hz, tsupport_zero] using hy
  exact Set.notMem_empty y hempty

/-- The entire angular integral is literally zero on this scale,
with any angular phase or branch factor, without an oscillatory
estimate or approximation. -/
theorem tubeNonstatBase_angular_integral_zero_of_Reta_le_one
    (high : Bool) (e L Q : ℝ) (j : ℕ) (χ : ℝ → ℂ)
    {ζ : ℝ → ℝ} (FreqMid : ℝ → ℝ) (D E : ℝ × ℝ → ℝ)
    {G R q η g : ℝ}
    (hζ : LowPlateauDot ζ) (hL : 0 < L)
    (hR : 0 < R) (hη : 0 < η) (hRη : R*η ≤ 1)
    (hg : |g| ≤ G) (hcap : 4*Real.sqrt (shearB e)*G ≤ L)
    (x : TubeNonstatFreeCoord) (A : ℝ → ℂ) :
    (∫ θ in 0..2*Real.pi, tubeNonstatBase high e L Q j χ ζ FreqMid D E
      (1/R) q η g (x,θ) * A θ) = 0 := by
  have hz := tubeNonstatBase_eq_zero_of_Reta_le_one high e L Q j χ FreqMid D E
    (q := q) hζ hL hR hη hRη hg hcap
  simp only [hz,Pi.zero_apply,zero_mul,intervalIntegral.integral_zero]

#print axioms tubeNonstatBase_eq_zero_of_Reta_le_one
#print axioms tubeNonstatBase_Reta_gt_one_of_tsupport
#print axioms tubeNonstatBase_angular_integral_zero_of_Reta_le_one
end Wigner.Opposing.Tube
