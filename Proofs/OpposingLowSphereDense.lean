module
public import OpposingLowCartesianPhysical
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

@[expose] public section

/-! Density of continuous real exponentials on the probability sphere. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Wigner.Opposing.Tube Algebra Submodule
open scoped InnerProductSpace Topology

def sphereExponential (v : TubeE4) : C(TubeSphere,ℂ) :=
  ⟨fun x => (Real.exp ⟪v,(x:TubeE4)⟫_ℝ : ℂ),by fun_prop⟩

def sphereAlgebra : StarSubalgebra ℂ C(TubeSphere,ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (range sphereExponential)
  star_mem' := by
    change Algebra.adjoin ℂ (range sphereExponential) ≤
      star (Algebra.adjoin ℂ (range sphereExponential))
    refine Algebra.adjoin_le ?_
    rintro _ ⟨v,rfl⟩
    refine Algebra.subset_adjoin ⟨v,?_⟩
    ext x
    exact (Complex.conj_ofReal _).symm

theorem sphereAlgebra_span :
    sphereAlgebra.toSubalgebra.toSubmodule = Submodule.span ℂ (range sphereExponential) := by
  apply Algebra.adjoin_eq_span_of_subset
  refine Subset.trans ?_ Submodule.subset_span
  intro f hf
  refine Submonoid.closure_induction (fun _ => id) ⟨0,?_⟩ ?_ hf
  · ext x
    simp [sphereExponential]
  · rintro _ _ _ _ ⟨v,rfl⟩ ⟨w,rfl⟩
    refine ⟨v+w,?_⟩
    ext x
    simp [sphereExponential,inner_add_left,Real.exp_add]

theorem sphereAlgebra_separates : sphereAlgebra.SeparatesPoints := by
  intro x y hxy
  let v := (x:TubeE4)-(y:TubeE4)
  refine ⟨_,⟨sphereExponential v,Algebra.subset_adjoin ⟨v,rfl⟩,rfl⟩,?_⟩
  intro he
  change (Real.exp ⟪v,(x:TubeE4)⟫_ℝ : ℂ) = (Real.exp ⟪v,(y:TubeE4)⟫_ℝ : ℂ) at he
  have h := Real.exp_injective (Complex.ofReal_injective he)
  have hz : ⟪v,v⟫_ℝ = 0 := (inner_sub_right _ _ _).trans (sub_eq_zero.mpr h)
  exact hxy (Subtype.ext (sub_eq_zero.mp (inner_self_eq_zero.mp hz)))

theorem sphereExponential_dense :
    (Submodule.span ℂ (range sphereExponential)).topologicalClosure = ⊤ := by
  rw [← sphereAlgebra_span]
  exact congrArg (fun A : StarSubalgebra ℂ C(TubeSphere,ℂ) => A.toSubalgebra.toSubmodule)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
      _ sphereAlgebra_separates)

def sphereLp : C(TubeSphere,ℂ) →L[ℂ] TubeAngularL2 :=
  ContinuousMap.toLp 2 tubeSphereProb ℂ

theorem sphereExponential_lp_dense :
    (Submodule.span ℂ (range (sphereLp ∘ sphereExponential))).topologicalClosure = ⊤ := by
  have hd : DenseRange sphereLp := ContinuousMap.toLp_denseRange ℂ tubeSphereProb ℂ (by simp)
  have hh := hd.topologicalClosure_map_submodule sphereExponential_dense
  rw [Submodule.map_span,← Set.range_comp] at hh
  exact hh

end Flandrin.OpposingTemporal.Stationary.Low
