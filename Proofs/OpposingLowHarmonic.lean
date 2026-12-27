module
public import OpposingLowFubini

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

open Flandrin.OpposingCutoff Flandrin.OpposingByParts
variable {ι : Type} {β a b c d r δ μ A ε η K : ℝ}

variable {L V δ₀ e : ℝ} {s : Params} {χ : ℝ → ℂ} {H : VAmplitude} {p : Physical} {g : ℝ}

def outEnergy (s : Params) (U : ℝ) := s.R*U
def inEnergy (s : Params) (W : ℝ) := s.R*(s.q^2*s.rho^2*W)

/-- Angular integral in the convention of the manuscript, for complex
argument and integer harmonic order n. -/
def harmonicI (n : ℕ) (w : ℂ) :=
  ((2*Real.pi:ℝ):ℂ)⁻¹ * ∫ θ in 0..2*Real.pi,
    Complex.exp (w*Real.cos θ - (n:ℂ)*θ*Complex.I)

def diagonal (β : ℝ) (ξ : ℂ) (t u v : ℝ) := -coeffA β ξ t*u - coeffB β ξ t*v
def argument (β : ℝ) (ξ : ℂ) (t u v : ℝ) := coeffC β ξ t*(√(u*v):ℝ)

theorem mixed_energy (hr : 0 ≤ s.R) (hq : 0 ≤ s.q) (hp : 0 ≤ s.rho)
    {U W : ℝ} (hu : 0 ≤ U) (θ : ℝ) :
    scalarProd (s.X U) ((withAngle s θ).Y W) =
      √(outEnergy s U*inEnergy s W)*Real.cos θ := by
  change scalarProd (fun j => √s.R * vecX U j)
    (fun j => s.q*√s.R * vecY s.rho (cos θ) (sin θ) W j) = _
  rw [scalarProd_scale,mixed hu,show √s.R*(s.q*√s.R)=s.q*(√s.R)^2 by ring,Real.sq_sqrt hr]
  rw [show outEnergy s U*inEnergy s W = (s.q*s.R*s.rho)^2*(U*W) by
    unfold outEnergy inEnergy; ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
  ring

theorem exponent_eq (hr : 0 ≤ s.R) (hq : 0 ≤ s.q) (hp : 0 ≤ s.rho)
    {U W : ℝ} (hu : 0 ≤ U) (hw : 0 ≤ W)
    (β : ℝ) (ξ : ℂ) (t θ : ℝ) :
    Wigner.Opposing.Tube.exponent β ξ t ((withAngle s θ).X U) ((withAngle s θ).Y W) =
      diagonal β ξ t (outEnergy s U) (inEnergy s W) +
      argument β ξ t (outEnergy s U) (inEnergy s W)*Real.cos θ := by
  have hx : squareNorm ((withAngle s θ).X U) = outEnergy s U := by
    change squareNorm (fun j => √s.R * vecX U j) = _
    rw [squareNorm_scale,Real.sq_sqrt hr,squareX hu]
    rfl
  have hy : squareNorm ((withAngle s θ).Y W) = inEnergy s W := by
    change squareNorm (fun j => s.q*√s.R * vecY s.rho (cos θ) (sin θ) W j) = _
    rw [squareNorm_scale,mul_pow,Real.sq_sqrt hr,squareY hw,inEnergy]
    ring
  have hm : scalarProd ((withAngle s θ).X U) ((withAngle s θ).Y W) =
      √(outEnergy s U*inEnergy s W)*Real.cos θ := mixed_energy hr hq hp hu θ
  rw [Wigner.Opposing.Tube.exponent,hx,hy,hm,diagonal,argument,Complex.ofReal_mul,mul_assoc]

theorem harmonic_identity (D w k : ℂ) (n : ℕ) :
    ((2*Real.pi:ℝ):ℂ)⁻¹ * (∫ θ in 0..2*Real.pi, k * wave (-(n:ℝ)*θ) *
      Complex.exp (D + w*Real.cos θ)) =
    k*Complex.exp D*harmonicI n w := by
  have he (θ : ℝ) : k * wave (-(n:ℝ)*θ) * Complex.exp (D + w*Real.cos θ) =
      (k*Complex.exp D)*Complex.exp (w*Real.cos θ - (n:ℂ)*θ*Complex.I) := by
    rw [wave,sub_eq_add_neg,Complex.exp_add,Complex.exp_add]
    push_cast
    rw [neg_mul,neg_mul]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,harmonicI,mul_left_comm]

end Flandrin.OpposingTemporal.Stationary.Low
