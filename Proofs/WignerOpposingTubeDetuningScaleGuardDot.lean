module
public import WignerOpposingTubeFixedDressedDot
public import Mathlib.Analysis.Real.Sqrt
@[expose] public section

/-! Exact retained detuning scale guard.

The literal inner cutoff is zero when Rη ≤ 1, once its fixed
cutoff scale L is at least 4√b G.  The estimate uses the second
square root in the actual rationalized coordinate, so it requires
only positive time z, not a separate chart-domain hypothesis.
It holds for q=1 as well as for the high band. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set
open Flandrin.OpposingTemporal.Stationary.Low
  (LowPlateauDot plateauRatio_eq_dot)
open scoped ContDiff Topology

/-- The true normalized detuning quotient is bounded independently
of q, σ and η, including at the normalized limiting chart. -/
theorem tubeHighDetuneUnit_abs_le (e : ℝ) {x : TubeHighJointCoord}
    (hz : 0 < x 6) :
    |tubeHighDetuneUnit e x| ≤ 4 * Real.sqrt (shearB e) * |x 5| := by
  let b := shearB e
  have hb : 0 < b := by dsimp [b, shearB]; positivity
  let T := highRoot b (tubeHighChartP x).2
  let S := Real.sqrt ((x 2)^2 + b*(x 6)^2)
  have hT : 0 ≤ T := by
    dsimp [T, highRoot]
    exact Real.sqrt_nonneg _
  have hS : Real.sqrt b * x 6 ≤ S := by
    calc
      _ = Real.sqrt (b*(x 6)^2) := by
        rw [Real.sqrt_mul hb.le, Real.sqrt_sq hz.le]
      _ ≤ S := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg (x 2)))
  have hD : Real.sqrt b * x 6 ≤ T+S := hS.trans (le_add_of_nonneg_left hT)
  have hDpos : 0 < T+S :=
    (mul_pos (Real.sqrt_pos.2 hb) hz).trans_le hD
  have hN : |4*b*x 6*x 5| = 4*b*x 6*|x 5| := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4*b*x 6)]
  change |4*b*x 6*x 5/(T+S)| ≤ 4*Real.sqrt b*|x 5|
  rw [abs_div, abs_of_pos hDpos, hN]
  apply (div_le_iff₀ hDpos).2
  calc
    _ = 4*(Real.sqrt b)^2*x 6*|x 5| := by rw [Real.sq_sqrt hb.le]
    _ = (4*Real.sqrt b*|x 5|)*(Real.sqrt b*x 6) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hD (by positivity)

/-- If the normalized inner scale x₃ is at least one, the exact
plateau kills the retained detuning factor. No asymptotic mask
replacement or dividing by a zero cutoff parameter is needed. -/
theorem tubeHighDetuneRetained_zero_of_unit_scale {e L : ℝ}
    {ζ : ℝ → ℝ} (hζ : LowPlateauDot ζ) (hL : 0 < L)
    {x : TubeHighJointCoord} (hz : 0 < x 6)
    (hk : 1 ≤ x 3) (hcap : 4*Real.sqrt (shearB e)*|x 5| ≤ L) :
    tubeHighDetuneRetained e L ζ x = 0 := by
  have hd : 0 < L*x 3 := mul_pos hL (zero_lt_one.trans_le hk)
  have hLd : L ≤ L*x 3 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hk hL.le
  have hU : |tubeHighDetuneUnit e x| ≤ L*x 3 :=
    (tubeHighDetuneUnit_abs_le e hz).trans (hcap.trans hLd)
  have hr : |tubeHighDetuneUnit e x/(L*x 3)| ≤ 1 := by
    rw [abs_div, abs_of_pos hd]
    exact (div_le_one hd).2 hU
  rw [tubeHighDetuneRetained, plateauRatio_eq_dot ζ _ _ hd.ne',
    hζ.one _ hr, sub_self]

/-- On the literal Fin10 physical chart x₃=1/(Rη), so the full
boundary case Rη=1 also lies in the removed inner plateau. -/
theorem tubePhysicalDetuneRetained_zero_of_Reta_le_one
    {e L G R q η g z U V θ : ℝ} {ζ : ℝ → ℝ}
    (hζ : LowPlateauDot ζ) (hL : 0 < L)
    (hR : 0 < R) (hη : 0 < η) (hRη : R*η ≤ 1)
    (hg : |g| ≤ G) (hcap : 4*Real.sqrt (shearB e)*G ≤ L)
    (hz : 0 < z) :
    tubeHighDetuneRetained e L ζ
      (tubePhysicalChartPoint (1/R) q η g z U V θ) = 0 := by
  let x := tubePhysicalChartPoint (1/R) q η g z U V θ
  have h3 : x 3 = (1/R)/η :=
    congrArg (fun y : TubeHighJointCoord => y 3)
      (tubePhysicalChartPoint_eq (1/R) q η g z U V θ)
  have h5 : x 5 = g :=
    congrArg (fun y : TubeHighJointCoord => y 5)
      (tubePhysicalChartPoint_eq (1/R) q η g z U V θ)
  have h6 : x 6 = z :=
    congrArg (fun y : TubeHighJointCoord => y 6)
      (tubePhysicalChartPoint_eq (1/R) q η g z U V θ)
  have hk : 1 ≤ x 3 := by
    rw [h3, div_div]
    exact (one_le_div₀ (mul_pos hR hη)).2 hRη
  have hcapx : 4*Real.sqrt (shearB e)*|x 5| ≤ L := by
    rw [h5]
    have hh : 0 ≤ 4*Real.sqrt (shearB e) := by positivity
    exact (mul_le_mul_of_nonneg_left hg hh).trans hcap
  have hzx : 0 < x 6 := by rw [h6]; exact hz
  exact tubeHighDetuneRetained_zero_of_unit_scale hζ hL hzx hk hcapx

/-- All of the actual retained mask, including either frequency
branch and any angular branch weight, vanishes on the removed
scale. This does not impose a new restriction on the radial mask. -/
theorem tubeActualHighMask_zero_of_Reta_le_one
    (high : Bool) (e L Q : ℝ) {ζ : ℝ → ℝ}
    (FreqMid : ℝ → ℝ) (D E : ℝ × ℝ → ℝ) (W : ℝ → ℝ)
    {G R q η g z U V θ : ℝ}
    (hζ : LowPlateauDot ζ) (hL : 0 < L)
    (hR : 0 < R) (hη : 0 < η) (hRη : R*η ≤ 1)
    (hg : |g| ≤ G) (hcap : 4*Real.sqrt (shearB e)*G ≤ L)
    (hz : 0 < z) :
    tubeActualHighMask high e L Q ζ FreqMid D E W
      (tubePhysicalChartPoint (1/R) q η g z U V θ) = 0 := by
  have hD := tubePhysicalDetuneRetained_zero_of_Reta_le_one
    (e := e) (q := q) (U := U) (V := V) (θ := θ) hζ hL hR hη hRη hg hcap hz
  simp only [tubeActualHighMask, hD, mul_zero, zero_mul, Complex.ofReal_zero]

/-- The actual SOURCE049 normalized complex dressed amplitude is
zero before either the angular or temporal estimates are used. -/
theorem tubeFixedDressedAmplitude_zero_of_Reta_le_one
    (high : Bool) (e L Q : ℝ) (j : ℕ) (χ : ℝ → ℂ)
    {ζ : ℝ → ℝ} (FreqMid : ℝ → ℝ) (D E : ℝ × ℝ → ℝ) (W : ℝ → ℝ)
    {G R q η g z U V θ : ℝ}
    (hζ : LowPlateauDot ζ) (hL : 0 < L)
    (hR : 0 < R) (hη : 0 < η) (hRη : R*η ≤ 1)
    (hg : |g| ≤ G) (hcap : 4*Real.sqrt (shearB e)*G ≤ L)
    (hz : 0 < z) :
    tubeFixedDressedAmplitude high e L Q j χ ζ FreqMid D E W
      (1/R) q η g (tubeFreeEnergyAngle z U V θ) = 0 := by
  have hm := tubeActualHighMask_zero_of_Reta_le_one high e L Q FreqMid D E W
    (q := q) (U := U) (V := V) (θ := θ) hζ hL hR hη hRη hg hcap hz
  change highDressedAmplitude e j q χ tubeHighChartP tubeHighChartZ
    (tubeActualHighMask high e L Q ζ FreqMid D E W) tubeHighChartX tubeHighChartY
    (tubePhysicalChartPoint (1/R) q η g z U V θ) = 0
  simp only [highDressedAmplitude, highDressedScalar, hm, mul_zero, zero_mul]

/-- Any nonzero actual dressed point in positive time lies in the
strict retained scale. The weak ≥1 used by the packet estimates
is therefore automatic, not an additional physical hypothesis. -/
theorem tubeFixedDressedAmplitude_Reta_gt_one_of_nonzero
    (high : Bool) (e L Q : ℝ) (j : ℕ) (χ : ℝ → ℂ)
    {ζ : ℝ → ℝ} (FreqMid : ℝ → ℝ) (D E : ℝ × ℝ → ℝ) (W : ℝ → ℝ)
    {G R q η g z U V θ : ℝ}
    (hζ : LowPlateauDot ζ) (hL : 0 < L)
    (hR : 0 < R) (hη : 0 < η) (hg : |g| ≤ G)
    (hcap : 4*Real.sqrt (shearB e)*G ≤ L) (hz : 0 < z)
    (h : tubeFixedDressedAmplitude high e L Q j χ ζ FreqMid D E W
      (1/R) q η g (tubeFreeEnergyAngle z U V θ) ≠ 0) :
    1 < R*η := by
  by_contra hn
  exact h (tubeFixedDressedAmplitude_zero_of_Reta_le_one high e L Q j χ FreqMid D E W
    hζ hL hR hη (le_of_not_gt hn) hg hcap hz)

#print axioms tubeHighDetuneUnit_abs_le
#print axioms tubeHighDetuneRetained_zero_of_unit_scale
#print axioms tubePhysicalDetuneRetained_zero_of_Reta_le_one
#print axioms tubeActualHighMask_zero_of_Reta_le_one
#print axioms tubeFixedDressedAmplitude_zero_of_Reta_le_one
#print axioms tubeFixedDressedAmplitude_Reta_gt_one_of_nonzero
end Wigner.Opposing.Tube
