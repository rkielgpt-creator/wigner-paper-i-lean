module
public import WignerSupplementGeneralAnalyticGroupInterfaceDot
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public section
noncomputable section
namespace Wigner.SupplementPV
open Set Filter Metric MeasureTheory Flandrin.Graph
open scoped ContDiff Topology

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A compact parameter set need not be convex. Use local Lipschitz
bounds on a compact collar and specialize to points with the same parameter. -/
theorem paper_line_amplitude_collar (K : Set X) (hK : IsCompact K) (A : X → ℝ → ℂ)
    (hA : ∀ u ∈ K, ContDiffAt ℝ ∞ (Function.uncurry A) (u,0)) :
    ∃ R D : ℝ, 0 < R ∧ 0 ≤ D ∧ ∀ u ∈ K,
      ContinuousOn (A u) (Icc (-R) R) ∧ ‖A u 0‖ ≤ D ∧
        ∀ t : ℝ, |t| ≤ R → ‖A u t - A u 0‖ ≤ D*|t| := by
  let F := Function.uncurry A
  have ha (u : X) (hu : u ∈ K) : ContDiffAt ℝ 1 F (u,0) :=
    (hA u hu).of_le (by simp)
  obtain ⟨R,hR,h⟩ := compact_tube (p := fun z => ContDiffAt ℝ 1 F z)
    hK (fun u hu => (ha u hu).eventually (by simp))
  let T := K ×ˢ Icc (-R) R
  have hc : IsCompact T := hK.prod isCompact_Icc
  have hloc : LocallyLipschitzOn T F := by
    rintro ⟨u,t⟩ ⟨hu,ht⟩
    obtain ⟨L, U, hU, hL⟩ := (h u hu t (abs_le.mpr ht)).exists_lipschitzOnWith
    exact ⟨L,U,nhdsWithin_le_nhds hU,hL⟩
  obtain ⟨L,hL⟩ := hloc.exists_lipschitzOnWith_of_compact hc
  obtain ⟨D,hD⟩ := hc.exists_bound_of_continuousOn hL.continuousOn
  refine ⟨R,max D L,hR,by positivity,?_⟩
  intro u hu
  have hz : (u,(0:ℝ)) ∈ T := ⟨hu, neg_nonpos.mpr hR.le, hR.le⟩
  refine ⟨?_,(hD _ hz).trans (le_max_left _ _),?_⟩
  · intro y hy
    exact ((h u hu y (abs_le.mpr hy)).continuousAt.comp
      (show ContinuousAt (fun t : ℝ => (u,t)) y by fun_prop)).continuousWithinAt
  · intro t ht
    have h' := hL.norm_sub_le (show (u,t) ∈ T from ⟨hu,abs_le.mp ht⟩) hz
    have ht' : ‖A u t - A u 0‖ ≤ L * |t| := by
      simpa [Prod.norm_def,Real.norm_eq_abs,F] using h'
    exact ht'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))

#print axioms paper_line_amplitude_collar

end Wigner.SupplementPV
