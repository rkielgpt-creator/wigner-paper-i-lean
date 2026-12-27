module
public import OpposingLowPolarDensity

@[expose] public section

/-! The normalized radial transforms give all of Cartesian L².
Checking a bounded operator on projected angular tensors suffices. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Wigner.Opposing.Tube Filter Flandrin.OpposingShell
open OpposingCutoff.Small (Four)
open scoped InnerProductSpace Topology

theorem zonal_tensors_total (x : Data Four)
    (hx : ∀ l g f, ⟪x,cartesianLift (angularZonalProj l g) f⟫_ℂ = 0) : x = 0 := by
  apply cartesian_tensors_total x
  intro g f
  let L := (innerSL ℂ x).comp (angularLift f)
  have hk : (⨆ l, harmonicSpace l) ≤ L.toLinearMap.ker := by
    refine iSup_le fun l h hh => ?_
    have he := hx l h f
    rw [(harmonicSpace_mem l h).mp hh] at he
    exact he
  have ht := Submodule.topologicalClosure_minimal _ hk L.isClosed_ker
  rw [harmonicSpace_dense] at ht
  exact ht (Submodule.mem_top : g ∈ (⊤ : Submodule ℂ TubeAngularL2))

theorem cartesian_operator_ext {S T : Operator Four}
    (h : ∀ l g f, S (cartesianLift (angularZonalProj l g) f) =
      T (cartesianLift (angularZonalProj l g) f)) : S = T := by
  open ContinuousLinearMap in
  apply adjoint.injective
  ext x : 1
  apply sub_eq_zero.mp
  apply zonal_tensors_total
  intro l g f
  rw [inner_sub_left,ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left,h,sub_self]

theorem cartesian_operator_ext_basis {S T : Operator Four}
    (h : ∀ i f, S (harmonicCopy i f) = T (harmonicCopy i f)) : S = T := by
  apply cartesian_operator_ext
  intro l g f
  let y : harmonicSpace l :=
    ⟨angularZonalProj l g,(harmonicSpace_mem l _).mpr (angularZonalProj_idempotent l g)⟩
  have hs := (harmonicBasis l).hasSum_repr y
  let L := (angularLift f).comp (harmonicSpace l).subtypeL
  have he (i : harmonicLabels l) : S (L (harmonicBasis l i)) = T (L (harmonicBasis l i)) := by
    have hi := h ⟨l,i⟩ (energyCut f)
    change S (cartesianLift (harmonicVector ⟨l,i⟩) (energyCut f)) =
      T (cartesianLift (harmonicVector ⟨l,i⟩) (energyCut f)) at hi
    rwa [cartesianLift_cut] at hi
  have hS := (hs.mapL L).mapL S
  have hT := (hs.mapL L).mapL T
  simp only [map_smul,he] at hS hT
  exact hS.unique hT

theorem cartesian_expansion (x : Data Four) :
    HasSum (fun i => cartesianLift (harmonicVector i) (radialCoeff x i)) x := by
  let D (_ : HarmonicLabel) : positiveEnergy →L[ℂ] positiveEnergy := 1
  have hd (i) : ‖D i‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  obtain ⟨S,_,hs,he⟩ := modeCoeff_diagonal harmonicCopy_orthogonal zero_le_one hd
  have he' : S = 1 := cartesian_operator_ext_basis he
  rw [he'] at hs
  exact hs x

theorem cartesian_parseval (x : Data Four) :
    HasSum (fun i => ‖radialCoeff x i‖^2) (‖x‖^2) := by
  have ht := (cartesian_expansion x).norm.pow 2
  apply ht.congr'
  exact Eventually.of_forall fun I =>
    harmonicCopy_orthogonal.norm_sum (modeCoeff harmonicCopy x) I


theorem CartesianBlock.of_action {P : ℕ → Operator ℝ} {T : Operator Four}
    (h : ∀ l g f, T (cartesianLift (angularZonalProj l g) f) =
      cartesianLift (angularZonalProj l g) (P (l+1) f)) : CartesianBlock P T := by
  refine ⟨fun x => ?_,h⟩
  have he (i : HarmonicLabel) : T (cartesianLift (harmonicVector i) (radialCoeff x i)) =
      cartesianLift (harmonicVector i) (P (i.1+1) (radialCoeff x i)) := by
    have hh := h i.1 (harmonicVector i) (radialCoeff x i)
    rwa [harmonicVector_fixed] at hh
  simpa only [he] using (cartesian_expansion x).mapL T

theorem CartesianBlock.of_matrix {P : ℕ → Operator ℝ} {T : Operator Four}
    (h : ∀ l g f k a b, ⟪T (cartesianLift (angularZonalProj l g) f),
      cartesianLift (angularZonalProj k a) b⟫_ℂ =
      ⟪cartesianLift (angularZonalProj l g) (P (l+1) f),
      cartesianLift (angularZonalProj k a) b⟫_ℂ) : CartesianBlock P T := by
  apply CartesianBlock.of_action
  intro l g f
  apply sub_eq_zero.mp
  apply zonal_tensors_total
  intro k a b
  rw [inner_sub_left,h,sub_self]

end Flandrin.OpposingTemporal.Stationary.Low
