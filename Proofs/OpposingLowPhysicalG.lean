module
public import OpposingLowChirp

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

open Flandrin.OpposingCutoff Flandrin.OpposingByParts
variable {ι : Type} {β a b c d r δ μ A ε η K : ℝ}

variable {L V δ₀ e : ℝ} {s : Params} {χ : ℝ → ℂ} {H : VAmplitude} {p : Physical} {g : ℝ}

/-- The full integrand in the signed coordinate γ = ηg. It includes
the tube cutoff, harmonic, two scalar weights with both Jacobians,
and the physical Gaussian exponent. -/
def atPhysicalG (e : ℝ) (j : ℕ) (χ : ℝ → ℂ) (H : VAmplitude) (n : ℕ)
    (s : Params) (p : Physical) (g : ℝ) :=
  H (p,g) * (withG s g).tube e χ p.2.1 * wave (-(n:ℝ)*s.theta) *
    (withG s g).scalar e j p.2.1 *
    Complex.exp (Wigner.Opposing.Tube.exponent (shearB e) (frequency (1/s.R) (s.q*p.2.1))
      ((withG s g).time (shearB e) p.2.1) (s.X p.2.2) (s.Y p.1))

def resonantShell (e : ℝ) (j : ℕ) (χ : ℝ → ℂ) (H : VAmplitude) (n : ℕ) (s : Params) (U W : ℝ) :=
  (↑(s.lambda*s.rho):ℂ) * ∫ z in (1/2:ℝ)..2,
    ∫ g in (-2:ℝ)..2, atPhysicalG e j χ H n s (W,z,U) g

namespace Domain

variable (h : Domain e a b c d r δ μ δ₀ K V)
include h

theorem exact_g (j n : ℕ) (hh : ChartMask a b c d H)
    (hs : Shell δ₀ L s) (hc : Scene s K) (p : Physical) (g : ℝ) :
    atPhysicalG e j χ H n s p g = wave (-(n:ℝ)*s.theta) * atG e j χ H s p g := by
  by_cases hz : H (p,g) = 0
  · change H (p,g) * _ * _ * _ * _ = _ * (H (p,g) * _ * _ * _ * _)
    simp only [hz,zero_mul,mul_zero]
  have hg : g ∈ gBand := by by_contra hn; exact hz (hh.band _ _ hn)
  have hp : p ∈ basicBox a b c d := by by_contra hn; exact hz (hh.outside hn _)
  have hn := (h.cover _ (h.params hs hc) _ hp).1
  have hu : 0 ≤ p.2.2 := hn.2.2.1.le
  have hw : 0 ≤ p.1 := hn.1.le
  have ht := (h.panel.box hp).2.1
  have hg' := hs.within hg
  have hv := (hg'.valid h.le_one).mono h.small
  have he := hv.exponential h.band ht hu hw
  rw [Complex.exp_add,hv.phase_in_time (p:=p) h.band ht hu hw] at he
  change wave (s.lambda*p.2.1) *
    Complex.exp (Wigner.Opposing.Tube.exponent (shearB e) (frequency (1/s.R) (s.q*p.2.1))
      ((withG s g).time (shearB e) p.2.1) (s.X p.2.2) (s.Y p.1)) =
    polarGaussian (shearB e) (polarArg (Pars s,p,g)) * wave (realPhase (shearB e) s p g) at he
  rw [atPhysicalG,hg'.scalar_exact h.band hv j ht]
  change H (p,g) * tubeAt e χ (Pars s,p,g) * wave (-(n:ℝ)*s.theta) *
    (weight e j (weightArg (Pars s,p,g))*wave (s.lambda*p.2.1)) * _ =
      wave (-(n:ℝ)*s.theta) * (H (p,g) * tubeAt e χ (Pars s,p,g) *
        weight e j (weightArg (Pars s,p,g)) * polarGaussian (shearB e) (polarArg (Pars s,p,g)) *
        wave (realPhase (shearB e) s p g))
  rw [mul_assoc _ (polarGaussian _ _),← he]
  ring

theorem kernel_eq_g (j n : ℕ) (hχ : ContDiff ℝ ∞ χ) (hh : ChartMask a b c d H)
    (hs : Shell δ₀ L s) (hc : Scene s K) :
    resonantShell e j χ H n s = fun U W =>
      wave (-(n:ℝ)*s.theta) * resonance (shearB e) V s (transAmp e j χ H s) U W := by
  funext U W
  unfold resonantShell resonance
  simp only [h.exact_g j n hh hs hc,intervalIntegral.integral_const_mul,
    h.chirp j hχ hh hs hc,critValue]
  rw [mul_left_comm]

end Domain

end Flandrin.OpposingTemporal.Stationary.Low
