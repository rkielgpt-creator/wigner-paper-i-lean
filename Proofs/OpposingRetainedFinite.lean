module
public import OpposingRetainedPair

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin Flandrin.OpposingGlobal Wigner.PaperOneTrapasso
open scoped ComplexConjugate

/-- Arbitrary finite angular tensors in the physical Hilbert space.
The radial coefficients may depend on the angular index. -/
def retainedPhysicalField {ι : Type*} (I : Finset ι)
    (g : ι → TubeAngularL2) (f : ι → PhysicalKernelL2Dot) : PhysicalH 4 :=
  ∑ i ∈ I, retainedPhysicalTensor (g i) (f i)

/-- On an orthogonal family, even with repeated harmonic degrees,
the physical pairing becomes a single sum of scalar pairings. -/
theorem retained_global_finite {ι : Type*} (I : Finset ι)
    (ℓ : ι → ℕ) (h g : ι → TubeAngularL2) (v f : ι → PhysicalKernelL2Dot)
    (hg : ∀ i ∈ I, angularZonalProj (ℓ i) (g i) = g i)
    (ho : ∀ i ∈ I, ∀ k ∈ I, k ≠ i → inner ℂ (h k) (g i) = 0)
    {σ K : ℝ} (hσ : 0 < σ) (hK : 0 < K) (e τ t : ℝ) :
    inner ℂ (retainedPhysicalField I h v)
      (globalShearFamily 4 e hσ (τ,t) (retainedPhysicalField I g f)) =
    ∑ i ∈ I, retainedScalarPair (shearB e) σ τ t K (fun _ => 1) (ℓ i)
      (retainedRescale K (v i)) (retainedRescale K (f i)) * inner ℂ (h i) (g i) := by
  classical
  unfold retainedPhysicalField
  rw [map_sum,inner_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have he (k : ι) := retained_global_pair hσ hK e τ t (ℓ i) (h k) (g i) (v k) (f i)
  simp only [hg i hi] at he
  rw [sum_inner,Finset.sum_eq_single_of_mem i hi]
  · exact he i
  · intro k hk hki
    rw [he,ho i hi k hk hki,mul_zero]

/-- The projections themselves supply the hypotheses for distinct
degrees without any choice of spherical harmonic basis. -/
theorem retained_global_diagonal (I : Finset ℕ)
    (h g : ℕ → TubeAngularL2) (v f : ℕ → PhysicalKernelL2Dot)
    {σ K : ℝ} (hσ : 0 < σ) (hK : 0 < K) (e τ t : ℝ) :
    inner ℂ (retainedPhysicalField I (fun i => angularZonalProj i (h i)) v)
      (globalShearFamily 4 e hσ (τ,t)
        (retainedPhysicalField I (fun i => angularZonalProj i (g i)) f)) =
    ∑ i ∈ I, retainedScalarPair (shearB e) σ τ t K (fun _ => 1) i
      (retainedRescale K (v i)) (retainedRescale K (f i)) *
        inner ℂ (angularZonalProj i (h i)) (angularZonalProj i (g i)) :=
  retained_global_finite I id _ _ v f
    (fun i _ => angularZonalProj_idempotent i (g i))
    (fun i _ k _ hki => angularZonalProj_orthogonal hki (h k) (g i)) hσ hK e τ t

#print axioms retained_global_finite
#print axioms retained_global_diagonal
end Wigner.Opposing.Tube
