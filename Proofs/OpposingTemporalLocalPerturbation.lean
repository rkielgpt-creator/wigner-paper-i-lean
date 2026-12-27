module
public import OpposingTemporalLocalAffine

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Local
open MeasureTheory Real Set Filter
open scoped ContDiff Interval Topology

open Flandrin.OpposingCutoff Flandrin.OpposingByParts
attribute [local instance] Measure.Subtype.measureSpace

variable {ι : Type} {a b c d z₀ z₁ r : ℝ} {Θ : ι → Phase}

theorem BoxGuard.kernel_eq (g : BoxGuard a b c d z₀ z₁ r)
    {F : Phase} {C L p ρ : ℝ} {H : ℝ → ℝ → ℝ → ℂ}
    (hp : Packet a b c d z₀ z₁ C L p ρ H) :
    original z₀ z₁ L ρ F H = original z₀ z₁ L ρ (g.extend F) H := by
  funext t w
  unfold original
  congr 1
  apply intervalIntegral.integral_congr
  intro z hz
  rw [uIcc_of_le hp.time] at hz
  by_cases hh : H z w t = 0
  · simp only [hh,zero_mul]
  · have hs := hp.support.subset (subset_tsupport _ (show
        (w,z,t) ∈ Function.support (Function.uncurry (entry H)) from hh))
    have he : g.map (w,z,t) = (w,z,t) :=
      (g.fixed _ ⟨Ioo_subset_Icc_self hs.1,hz,hs.2.2⟩).eq_of_nhds
    simp only [extend,he]
    rfl

/-- Arbitrary perturbations have the rough estimate under the same local
smoothness convention. The Hessian is tested only on the support box. -/
theorem perturbation (hab : a ≤ b) (hcd : c ≤ d) (hz : z₀ ≤ z₁) (hr : 0 < r)
    (h : Control (region a b c d z₀ z₁ r) (fun i => phaseFunction (Θ i)))
    (ha : ∀ i, nearAffine a b c d z₀ z₁ (Θ i)) (C : ℝ) :
    ∃ K, ∀ i, ∀ (p L ρ : ℝ) (H : ℝ → ℝ → ℝ → ℂ),
      Packet a b c d z₀ z₁ C L p ρ H →
      ∀ f : energy a b,
        MemLp (applyKernel (original z₀ z₁ L ρ (Θ i) H) f) 2 ∧
        ltwo (applyKernel (original z₀ z₁ L ρ (Θ i) H) f) ≤ K * (√L*ρ) * ‖f‖ := by
  let g := guardBox hab hcd hz hr
  have he := g.control h
  have hs := g.smooth_ext h
  obtain ⟨R,N,hR,hN,ht⟩ := he.tail hs hz hcd
  obtain ⟨B,hB,hg⟩ := he.regular_general hs hab hR 4
  refine ⟨roughCost a b c d z₀ z₁ R N C (3/16) (1/16) (1/16) B,?_⟩
  intro i p L ρ H hp
  rw [g.kernel_eq hp]
  exact perturbation_uniform (hs i) (g.near (ha i)) hR hN hB (ht i) (hg i) hp

#print axioms perturbation

end Flandrin.OpposingTemporal.Stationary.Local
