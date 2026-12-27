module
public import OpposingProfileEta
public import OpposingProfileRho

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap Flandrin.InverseCutoff
open Flandrin.OpposingTemporal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff
open Real
open Flandrin.OpposingCutoff.Small (EnergyMask annularMask diskMask LowMask lowWeight)

/-- A finite product of signed detuning and radial-energy grids.
The same rectangle of indices works for every q in this low range. -/
structure ProfileGrid (M c₀ δ T : ℝ) where
  eta : Finset ℤ
  rho : Finset ℤ
  eta_bound : ∀ k ∈ eta, 1 ≤ M*dyadic k ∧ 2*dyadic k ≤ δ
  rho_bound : ∀ i ∈ rho, dyadic i ≤ 1
  eta_sum : ∀ γ : ℝ, 2*M⁻¹ < |γ| → |γ| ≤ 3*c₀ →
    ∑ k ∈ eta, actualZ (γ/dyadic k) = 1
  rho_sum : ∀ y : ℝ, 1/M^3 ≤ y →
    ∑ i ∈ rho, profileStep T (y/(dyadic i)^2) = (diskMask T).fn y

variable {M c₀ δ T : ℝ}

theorem profile_grid_exists (hM : 0 < M) (hT : 0 < T) (hc : 0 < c₀) (hcδ : 12*c₀ ≤ δ) :
    Nonempty (ProfileGrid M c₀ δ T) := by
  obtain ⟨E,he,hs⟩ := profile_signed_grid hM hc hcδ
  obtain ⟨R,hr,ht⟩ := profile_radial_grid hM hT
  exact ⟨E,R,he,hr,hs,ht⟩

def profileTriples (G : ProfileGrid M c₀ δ T) (I : Finset ℤ) : Finset Triple :=
  I ×ˢ (G.eta ×ˢ G.rho)

theorem profile_triples_bounds (G : ProfileGrid M c₀ δ T) (I : Finset ℤ)
    (p : Triple) (hp : p ∈ profileTriples G I) :
    p.1 ∈ I ∧ 2*dyadic p.2.1 ≤ δ ∧ dyadic p.2.2 ≤ 1 := by
  simp only [profileTriples,Finset.mem_product] at hp
  exact ⟨hp.1,(G.eta_bound _ hp.2.1).2,G.rho_bound _ hp.2.2⟩

theorem profile_triples_sum (G : ProfileGrid M c₀ δ T) {I : Finset ℤ} {i : ℤ}
    (hi : i ∈ I) (F : Triple → ℂ) :
    (∑ p ∈ profileTriples G I with p.1 = i, F p) =
      ∑ k ∈ G.eta, ∑ n ∈ G.rho, F (i,k,n) := by
  rw [Finset.sum_filter,profileTriples,Finset.sum_product]
  rw [Finset.sum_eq_single_of_mem i hi]
  · simp [Finset.sum_product]
  intro t _ ht
  simp [ht]

#print axioms profile_grid_exists
#print axioms profile_triples_bounds
#print axioms profile_triples_sum
end Flandrin.OpposingTemporal.Stationary.Low
