module
public import WalkAreaScale
public import Mathlib.Analysis.Normed.Operator.Banach

@[expose] public section

/-!
# Antiunitary invariance of the real spectrum

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's setup.tex 42 at 241ff29d.
-/

noncomputable section
namespace Wigner.Walk
open scoped ComplexConjugate

/-- An antiunitary involution intertwines the two operators shifted by any
real scalar. Bijectivity of the shifts thus agrees, and the bounded inverse
theorem gives equality of their real spectra. -/
theorem spectrum_antiunitary {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (J : H → H) (hi : Function.Involutive J)
    (ha : ∀ x y, J (x + y) = J x + J y) (hs : ∀ (a : ℂ) x, J (a • x) = conj a • J x)
    (hn : ∀ x, ‖J x‖ = ‖x‖) (A B : H →L[ℂ] H) (he : ∀ x, B (J x) = J (A x)) :
    spectrum ℝ B = spectrum ℝ A := by
  let U : H ≃ₗᵢ⋆[ℂ] H :=
    { toFun := J
      invFun := J
      left_inv := hi
      right_inv := hi
      map_add' := ha
      map_smul' := hs
      norm_map' := hn }
  ext r
  have h : (algebraMap ℝ (H →L[ℂ] H) r - B) ∘ U = U ∘ (algebraMap ℝ (H →L[ℂ] H) r - A) := by
    funext x
    change r • U x - B (U x) = U (r • x - A x)
    rw [map_sub, ← Complex.coe_smul, ← Complex.coe_smul, map_smulₛₗ, Complex.conj_ofReal,
      show B (U x) = U (A x) from he x]
  rw [spectrum.mem_iff, spectrum.mem_iff, ContinuousLinearMap.isUnit_iff_bijective,
    ContinuousLinearMap.isUnit_iff_bijective, ← Function.Bijective.of_comp_iff _ U.bijective,
    h, Function.Bijective.of_comp_iff' U.bijective]

#print axioms spectrum_antiunitary
end Wigner.Walk
