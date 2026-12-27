module
public import OvalFlatGaussianDeterminant
public import OvalFlatGaussianFactor
public import OvalFlatGaussianFubini
public import OvalFlatWavePairPSD

@[expose] public section

/-! A negative integrable physical Wigner test for an even-order flat model. -/
noncomputable section
namespace Wigner.Oval

open Complex Real Filter Topology MeasureTheory Set Wigner.Fock
open scoped Topology

theorem negative_flat_polynomial_wave (k : ℕ) (hk : 4 ≤ k) {A : ℝ} (hA : 0 < A) :
    ∃ u : WaveSpace, Integrable (wignerLp 1 u u) ∧
      (∫ z in {z : ℂ | z.im < A*z.re^k}, wignerLp 1 u u z).re < 0 := by
  by_contra! hpositive
  apply flat_scaled_gaussian_determinant_impossible hk hA
  intro x d l _
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hp : 0 < σ := hσ
  let S : Set ℂ := {z : ℂ | z.im < A*z.re^k}
  have hPSD := flat_wigner_pair_psd (S := S) hpositive
    (integrable_flatGaussianWave_wigner hp x (l+d) (l+d))
    (integrable_flatGaussianWave_wigner hp x (l+d) (l-d))
    (integrable_flatGaussianWave_wigner hp x (l-d) (l+d))
    (integrable_flatGaussianWave_wigner hp x (l-d) (l-d))
  have hz := flatGaussianWave_subgraph_integral hp k A x l d
  have hu := flatGaussianWave_subgraph_integral hp k A x (l+d) 0
  have hv := flatGaussianWave_subgraph_integral hp k A x (l-d) 0
  simp only [add_zero, sub_zero] at hu hv
  have hfac (L D : ℝ) : (flatGaussianFactor σ L D : ℂ) =
      (2*(π : ℂ))⁻¹ * (2*(√(π*σ^2) : ℂ)) *
        Complex.exp (-((L : ℂ)^2+(D : ℂ)^2)/(σ : ℂ)^2) := by
    unfold flatGaussianFactor
    push_cast
    rfl
  dsimp only [S] at hPSD
  rw [hz, hu, hv, ← hfac, ← hfac, ← hfac] at hPSD
  exact flatGaussianFactor_cancel hp l d hPSD

#print axioms negative_flat_polynomial_wave

end Wigner.Oval
