module
public import HermiteRotation
public import WalkUnitary

@[expose] public section

/-!
# Physical dilation of the Hermite vacuum

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team following the bounded
planar team's setup.tex 33-41 and walk.tex 112-116 at d453a6b7. Account
5's HermiteTransform gives the normalized Gaussian, HermiteOrthonormal
its L² class, and HermiteRotation the physical wave space.
-/

noncomputable section
namespace Wigner.Walk
open Wigner.Fock MeasureTheory Real

/-- The coordinate dilation cancels the change of the Gaussian width
and the factor in front restores its normalization. -/
theorem vacuum_scale {b h : ℝ} (hb : 0 < b) (hh : 0 < h) (x : ℝ) :
    ((Real.sqrt b : ℂ)⁻¹) * hermite (h/b^2) 0 (x/b) = hermite h 0 x := by
  have hexp : (x/b)^2 / (2*(h/b^2)) = x^2 / (2*h) := by field_simp
  have hnorm : √(√(π*(h/b^2))) * √b = √(√(π*h)) := by
    rw [← mul_div_assoc, sqrt_div (by positivity), sqrt_sq hb.le,
      sqrt_div (by positivity), div_mul_cancel₀ _ (by positivity)]
  rw [hermite_zero_eq, hermite_zero_eq, hexp, ← mul_assoc, ← mul_inv_rev,
    ← Complex.ofReal_mul, hnorm]

/-- Every unitary realizing the physical dilation carries the vacuum
at parameter `h/b²` to the vacuum at `h`. -/
theorem vacuum_scale_lp {b h : ℝ} (hb : 0 < b) (hh : 0 < h) (U : WaveSpace ≃ₗᵢ[ℂ] WaveSpace)
    (hU : ∀ f : WaveSpace, ∀ᵐ x : ℝ, U f x = ((Real.sqrt b : ℂ)⁻¹) * f (x/b)) :
    U (hermiteLp (show 0 < h/b^2 by positivity) 0) = hermiteLp hh 0 := by
  have hh' : 0 < h/b^2 := by positivity
  have hrep : ∀ᵐ y : ℝ, hermiteLp hh' 0 y = hermite (h/b^2) 0 y :=
    (hermite_memLp hh' 0).coeFn_toLp
  apply Lp.ext
  filter_upwards [hU (hermiteLp hh' 0), ae_div hb hrep,
    (hermite_memLp hh 0).coeFn_toLp] with x hx hy hz
  rw [hx, hy, vacuum_scale hb hh]
  exact hz.symm

#print axioms vacuum_scale
#print axioms vacuum_scale_lp
end Wigner.Walk
