module
public import OpposingLowZonalSum

@[expose] public section

/-! Orthogonality of Cartesian radial lifts with orthogonal angular
factors. Distinct degree labels are not required. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open Real Set MeasureTheory Wigner.Opposing.Tube Flandrin.OpposingShell
open OpposingCutoff.Small
open scoped InnerProductSpace ComplexConjugate ENNReal

theorem polar_orthogonal {g h : TubeAngularL2} (hg : ⟪g,h⟫_ℂ = 0) (f k : ℝ → ℂ) :
    (∫ p, ⟪polarValue g f p,polarValue h k p⟫_ℂ ∂polarMeasure) = 0 := by
  have hz : (∫ ω, ⟪g ω,h ω⟫_ℂ ∂tubeSphereArea) = 0 := by
    rw [sphere_area_probability_measure,integral_smul_measure,← L2.inner_def,hg,smul_zero]
  have he (p : SphereRadius) : ⟪polarValue g f p,polarValue h k p⟫_ℂ =
      ⟪g p.1,h p.1⟫_ℂ * ⟪radialValue f p.2,radialValue k p.2⟫_ℂ := by
    simp only [polarValue,RCLike.inner_apply',map_mul]
    ring
  simp_rw [he]
  rw [polarMeasure,integral_prod_mul (fun ω => ⟪g ω,h ω⟫_ℂ)
    (fun r : Ioi (0:ℝ) => ⟪radialValue f r,radialValue k r⟫_ℂ),hz,zero_mul]

theorem spherical_orthogonal {g h : TubeAngularL2} (hg : ⟪g,h⟫_ℂ = 0) (f k : Data ℝ) :
    ⟪sphericalData g f,sphericalData h k⟫_ℂ = 0 := by
  rw [L2.inner_def]
  have hv : (∫ x, ⟪sphericalData g f x,sphericalData h k x⟫_ℂ) =
      ∫ x, ⟪sphericalLift g f x,sphericalLift h k x⟫_ℂ := by
    apply integral_congr_ae
    filter_upwards [sphericalData_ae g f,sphericalData_ae h k] with x hx hy
    rw [hx,hy]
  rw [hv,← polar_orthogonal hg f k,← polar_preserving.integral_comp
    (homeomorphUnitSphereProd TubeE4).measurableEmbedding]
  have he := integral_subtype_comap (μ:=volume) (measurableSet_singleton (0:TubeE4)).compl
    (fun x => ⟪sphericalLift g f x,sphericalLift h k x⟫_ℂ)
  rw [restrict_compl_singleton] at he
  rw [← he]
  apply integral_congr_ae
  filter_upwards with x
  exact congrArg₂ (inner ℂ) (congrFun (sphericalLift_comp g f) x)
    (congrFun (sphericalLift_comp h k) x)

theorem cartesianLift_orthogonal {g h : TubeAngularL2} (hg : ⟪g,h⟫_ℂ = 0) (f k : Data ℝ) :
    ⟪cartesianLift g f,cartesianLift h k⟫_ℂ = 0 := by
  let U : Data TubeE4 →ₗᵢ[ℂ] Data Four :=
    Lp.compMeasurePreservingₗᵢ ℂ tubeEuclideanCoordinates.symm
      tubeEuclideanCoordinates.symm.measurePreserving
  exact (U.inner_map_map _ _).trans (spherical_orthogonal hg f k)

variable {ι : Type*}

def liftedField (I : Finset ι) (G : ι → TubeAngularL2) (f : ι → Data ℝ) :=
  ∑ i ∈ I, cartesianLift (G i) (f i)

def OrthogonalFactors (I : Finset ι) (G : ι → TubeAngularL2) :=
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ⟪G i,G j⟫_ℂ = 0

theorem OrthogonalFactors.lifted_sq {I : Finset ι} {G : ι → TubeAngularL2}
    (hg : OrthogonalFactors I G) (f : ι → Data ℝ) :
    ‖liftedField I G f‖^2 = ∑ i ∈ I, ‖cartesianLift (G i) (f i)‖^2 := by
  classical
  let v i := cartesianLift (G i) (f i)
  have h : ⟪∑ i ∈ I, v i,∑ j ∈ I, v j⟫_ℂ = ∑ i ∈ I,⟪v i,v i⟫_ℂ := by
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro i hi
    rw [inner_sum]
    exact Finset.sum_eq_single_of_mem i hi (fun j hj hji =>
      cartesianLift_orthogonal (hg i hi j hj hji.symm) (f i) (f j))
  simp only [inner_self_eq_norm_sq_to_K] at h
  unfold liftedField
  exact_mod_cast h

end Flandrin.OpposingTemporal.Stationary.Low
