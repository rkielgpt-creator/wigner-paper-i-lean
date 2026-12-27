module
public import OpposingLowZonalKernel

@[expose] public section

/-! On a radial input multiplied by a zonal projection, integrating
the actual positive input energy gives the bounded scalar operator
already obtained in the dyadic synthesis argument. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open Real Set MeasureTheory Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell
open scoped ContDiff Interval Topology

variable {a b c d r e c₀ L K u : ℝ} {s : Params} {H : VAmplitude}
  {j l : ℕ} {χ : ℝ → ℂ} {ζ ψτ ψE : ℝ → ℝ}

def zonalAction (e c₀ L : ℝ) (j : ℕ) (χ : ℝ → ℂ) (ζ ψτ ψE : ℝ → ℝ)
    (H : VAmplitude) (s : Params) (g : TubeAngularL2) (f : ℝ → ℂ) (u : ℝ) :=
  ∫ v in Ioi (0:ℝ), f v • zonalBand e j χ
    (lowLiteralMaskDot (shearB e) c₀ L ζ ψτ ψE H s) s u v g

theorem zonal_action_eq (hp : Panel a b c d r) (hh : ChartMask a b c d H)
    (hs : LargeDetuning K s) (hu : 0 < u) (g : TubeAngularL2) (f : ℝ → ℂ) :
    zonalAction e c₀ L j χ ζ ψτ ψE H s (angularZonalProj l g) f u =
      energyAction (literalBand e c₀ L j χ ζ ψτ ψE H s (l+1)) f u • angularZonalProj l g := by
  have hR := zero_lt_one.trans_le hs.R
  have hq := hs.q
  have hr := hs.rho
  have hi : 0 < inputScale s := by unfold inputScale; positivity
  let G := literalBand e c₀ L j χ ζ ψτ ψE H s (l+1)
  have hz (v : ℝ) (hv : v ∉ Ioi (0:ℝ)) : G u v * f v = 0 := by
    refine mul_eq_zero_of_left ?_ _
    by_contra hn
    have hw := (literal_support hh e c₀ L j χ ζ ψτ ψE s (l+1) hs.R hq hr u v hn).1
    exact hv ((mul_pos hi (hp.margin.trans hp.left)).trans_le hw.1)
  rw [zonalAction,energyAction,← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    ← integral_smul_const]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v hv
  dsimp only
  rw [zonal_band_action hR hq hu (mem_Ioi.mp hv),smul_smul,mul_comm]
  rfl

theorem Represents.zonal_action {A : Operator ℝ}
    (h : Represents (literalBand e c₀ L j χ ζ ψτ ψE H s (l+1)) A)
    (hp : Panel a b c d r) (hh : ChartMask a b c d H)
    (hs : LargeDetuning K s) (g : TubeAngularL2) (f : Data ℝ) :
    ∀ᵐ u ∂volume, 0 < u →
      zonalAction e c₀ L j χ ζ ψτ ψE H s (angularZonalProj l g) f u =
        A f u • angularZonalProj l g := by
  filter_upwards [h f] with u hu hu'
  rw [hu,zonal_action_eq hp hh hs hu']

end Flandrin.OpposingTemporal.Stationary.Low
