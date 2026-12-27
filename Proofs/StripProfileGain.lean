module
public import StripProfileResidual
public import StripProfileFourier

@[expose] public section

/-! Section 8. Interfaces for the height, Fourier, and Stirling estimates. -/
noncomputable section
namespace Wigner.Oval.StripProfile
open Real Set Filter Topology Wigner.Strip.Generic
variable {s : ℝ} {symm boundary : Prop}

def shapeWeight (P : StripProfile s symm boundary) (k : ℕ) (L : ℝ) (z : ℂ) : ℂ :=
  let u := P.F z / (P.minRadius : ℂ)
  P.F z * Complex.exp ((L:ℂ)*(1-u^2)) * u^k

def FourierGain (P : StripProfile s symm boundary) : Prop :=
  ∃ c A : ℝ, 0 < c ∧ 2*c < 2*(1-exp (-2*s)) ∧ 0 < A ∧
    ∀ᶠ L : ℝ in atTop, ∃ k j : ℕ, Even k ∧ |(k:ℝ) - 2*exp (-2*s)*L| ≤ 1 ∧
      (j:ℝ) ≤ L/4 ∧ (symm → Even j) ∧
      A * exp (c*L) ≤ exp (s*j) * ‖coeff j (fun t : ℝ => P.shapeWeight k L t)‖

def StirlingGap (s : ℝ) : Prop :=
  ∀ c A C D m : ℝ, 0 < c → 2*c < 2*(1-exp (-2*s)) → 0 < A → 0 < C → 0 < D → 0 < m →
    ∀ᶠ L : ℝ in atTop, ∀ k j : ℕ, |(k:ℝ) - 2*exp (-2*s)*L| ≤ 1 → (j:ℝ) ≤ L/4 →
      let v := exp (-s*((k-j:ℕ):ℝ)) / m^2
      2*√(D*L*exp (-(2*(1-exp (-2*s))-c)*L)) <
        TestMask.prefactor k * (4*v*gammaDensity k L*(A*exp (c*L)/exp (s*j)/2) -
          C*v^2*gammaDensity k L)

end Wigner.Oval.StripProfile

