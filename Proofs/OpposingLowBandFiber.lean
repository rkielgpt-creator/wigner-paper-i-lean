module
public import OpposingLowBandIndices

@[expose] public section

/-! At fixed 2i+3j the input scale is M4^(i+j) and the output index
is 3(i+j)−(2i+3j). This permits a square sum on the entire strip
(Mq)²ρ³ ≤ 1, including the endpoint where the mass is of order one. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap Flandrin.InverseCutoff
open Flandrin.OpposingTemporal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff

variable {M D B : ℝ} {J : Finset Triple} {k s : ℤ}

theorem band_mass_fiber (hD : 0 ≤ D)
    (hs : ∀ p ∈ J, bandIndex p = s) (hk : ∀ p ∈ J, bandInput p = k)
    (h : ∀ p ∈ J, bandMass (dyadicParams M p) ≤ D) :
    ∑ p ∈ J, bandMass (dyadicParams M p) ≤ D*gridCost := by
  let b := (M * dyadic (3*k-s))^2 * (dyadic (s-2*k))^2
  have he (p) (hp : p ∈ J) : bandMass (dyadicParams M p) = b * dyadic p.2.1 := by
    have h₁ := hs p hp
    have h₂ := hk p hp
    unfold bandIndex at h₁
    unfold bandInput at h₂
    simp only [bandMass,Params.lambda,dyadicParams,b]
    rw [show 3*k-s=p.1 by omega,show s-2*k=p.2.2 by omega]
  have hi : InjOn (fun p : Triple => p.2.1) (J:Set Triple) := by
    rintro ⟨i₁,t₁,j₁⟩ h₁ ⟨i₂,t₂,j₂⟩ h₂ ht
    have ha := hs _ h₁
    have hb := hs _ h₂
    have hc := hk _ h₁
    have hd := hk _ h₂
    simp only [Prod.mk.injEq,bandIndex,bandInput] at ha hb hc hd ht ⊢
    omega
  have ht := scaled_grid_sum (B:=b) hD (J.image (fun p => p.2.1)) (by
    intro t ht
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ht
    exact (he p hp).symm.trans_le (h p hp))
  rw [Finset.sum_image hi] at ht
  exact (Finset.sum_congr rfl he).trans_le ht

theorem band_form_fiber (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hs : ∀ p ∈ J, bandIndex p = s) (hk : ∀ p ∈ J, bandInput p = k)
    (h : ∀ p ∈ J, bandMass (dyadicParams M p) ≤ D)
    {F : Triple → ℂ} (hF : ∀ p ∈ J, ‖F p‖ ≤ bandMass (dyadicParams M p)*B) :
    ‖∑ p ∈ J, F p‖ ≤ D*gridCost*B := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hF).trans ?_)
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (band_mass_fiber hD hs hk h) hB

end Flandrin.OpposingTemporal.Stationary.Low
