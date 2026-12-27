module
public import OpposingLowHarmonic

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

open Flandrin.OpposingCutoff Flandrin.OpposingByParts
variable {ι : Type} {β a b c d r δ μ A ε η K : ℝ}

variable {L V δ₀ e : ℝ} {s : Params} {χ : ℝ → ℂ} {H : VAmplitude} {p : Physical} {g : ℝ}

def angularPart (β : ℝ) (ξ : ℂ) (n : ℕ) (t u v : ℝ) :=
  Complex.exp (diagonal β ξ t u v)*harmonicI n (argument β ξ t u v)

/-- The energy kernel after isolating the angular integral. The
factor η/C is in Params.scalar. -/
def radialAt (e : ℝ) (j : ℕ) (χ : ℝ → ℂ) (H : VAmplitude) (n : ℕ)
    (s : Params) (p : Physical) (g : ℝ) :=
  H (p,g) * (withG s g).tube e χ p.2.1 * (withG s g).scalar e j p.2.1 *
    angularPart (shearB e) (frequency (1/s.R) (s.q*p.2.1)) n
      ((withG s g).time (shearB e) p.2.1) (outEnergy s p.2.2) (inEnergy s p.1)

theorem radialAt_eq (hp : Panel a b c d r) (hh : ChartMask a b c d H)
    (hr : 0 ≤ s.R) (hq : 0 ≤ s.q) (hρ : 0 ≤ s.rho) (e : ℝ) (j n : ℕ) (χ : ℝ → ℂ)
    (p : Physical) (g : ℝ) :
    ((2*Real.pi:ℝ):ℂ)⁻¹ * (∫ θ in 0..2*Real.pi,
      atPhysicalG e j χ H n (withAngle s θ) p g) =
    radialAt e j χ H n s p g := by
  by_cases hz : H (p,g) = 0
  · simp only [atPhysicalG,radialAt,hz,zero_mul,mul_zero,intervalIntegral.integral_zero]
  have hx : p ∈ basicBox a b c d := by
    by_contra hn
    exact hz (hh.outside hn _)
  have hu := (hp.margin.trans hp.right).le.trans hx.2.2.1
  have hw := (hp.margin.trans hp.left).le.trans hx.1.1
  let k := H (p,g) * (withG s g).tube e χ p.2.1 * (withG s g).scalar e j p.2.1
  let β := shearB e
  let ξ := frequency (1/s.R) (s.q*p.2.1)
  let t := (withG s g).time β p.2.1
  let D := diagonal β ξ t (outEnergy s p.2.2) (inEnergy s p.1)
  let w := argument β ξ t (outEnergy s p.2.2) (inEnergy s p.1)
  have he (θ : ℝ) : atPhysicalG e j χ H n (withAngle s θ) p g =
      k*wave (-(n:ℝ)*θ)*Complex.exp (D+w*Real.cos θ) := by
    change H (p,g) * (withG s g).tube e χ p.2.1 * wave (-(n:ℝ)*θ) *
      (withG s g).scalar e j p.2.1 *
      Complex.exp (Wigner.Opposing.Tube.exponent β ξ t
        ((withAngle s θ).X p.2.2) ((withAngle s θ).Y p.1)) = _
    rw [exponent_eq hr hq hρ hu hw β ξ t θ,mul_right_comm _ (wave _)]
  simp_rw [he]
  rw [harmonic_identity,mul_assoc]
  rfl

def sphericalConstant : ℂ := ((2*Real.pi:ℝ):ℂ)^2/2

def radialKernel (e : ℝ) (j : ℕ) (χ : ℝ → ℂ) (H : VAmplitude) (n : ℕ)
    (s : Params) (U W : ℝ) :=
  sphericalConstant * ((↑(s.lambda*s.rho):ℂ) * ∫ z in (1/2:ℝ)..2,
    ∫ g in (-2:ℝ)..2, radialAt e j χ H n s (W,z,U) g)

theorem Domain.radial_eq (h : Domain e a b c d r δ μ δ₀ K V) (j n : ℕ)
    (hχ : ContDiff ℝ ∞ χ) (hh : ChartMask a b c d H)
    (hs : Shell δ₀ L s) (hc : Scene s K) :
    radialKernel e j χ H n s = fun U W =>
      sphericalConstant * angularMean (harmonicFamily e j χ H n s) U W := by
  funext U W
  rw [h.inner_angle j n hχ hh hs hc]
  simp only [radialKernel,radialAt_eq h.panel hh (zero_le_one.trans hs.R) hs.q.le hs.rho.le]

end Flandrin.OpposingTemporal.Stationary.Low
