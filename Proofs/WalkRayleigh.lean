module
public import HermiteRotation
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder

@[expose] public section

/-!
# Testing a spectral upper bound on a unit vector

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team following the bounded
planar team's walk.tex 93-98 at d453a6b7. We adapt the operator order
argument in Wigner's EuclideanJets (Flandrin.spectrum_upper_of_rayleigh)
to an arbitrary spectral upper bound on Account 5's physical wave space
(HermiteRotation).
-/

noncomputable section
namespace Wigner.Walk
open Wigner.Fock

private theorem rayleigh_le_upper_aux {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H} (ha : IsSelfAdjoint A)
    {b : ℝ} (hb : ∀ x ∈ spectrum ℝ A, x ≤ b) {f : H} (hf : ‖f‖ = 1) :
    (inner ℂ f (A f)).re ≤ b := by
  have hle : A ≤ algebraMap ℝ (H →L[ℂ] H) b :=
    (le_algebraMap_iff_spectrum_le ha).mpr hb
  have hp := (ContinuousLinearMap.le_def.mp hle).re_inner_nonneg_right f
  change 0 ≤ (inner ℂ f (b • f - A f)).re at hp
  rw [inner_sub_right, ← Complex.coe_smul, inner_smul_right, inner_self_eq_norm_sq_to_K, hf] at hp
  simpa [sub_nonneg] using hp

/-- A real spectral upper bound dominates every unit-vector expectation. -/
theorem rayleigh_le_upper {A : WaveSpace →L[ℂ] WaveSpace} (ha : IsSelfAdjoint A)
    {b : ℝ} (hb : ∀ x ∈ spectrum ℝ A, x ≤ b) {f : WaveSpace} (hf : ‖f‖ = 1) :
    (inner ℂ f (A f)).re ≤ b :=
  rayleigh_le_upper_aux ha hb hf

#print axioms rayleigh_le_upper
end Wigner.Walk
