module
public import OpposingLowPositiveRadial

@[expose] public section

/-! Continuity in the angular variable of the normalized Cartesian lift. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Wigner.Opposing.Tube Flandrin.OpposingShell
open OpposingCutoff.Small (Four)
open scoped InnerProductSpace ENNReal

theorem direction_ae {p : TubeSphere → Prop} (h : ∀ᵐ ω ∂tubeSphereProb, p ω) :
    ∀ᵐ x ∂(volume : Measure TubeE4), ∀ h : x ≠ 0,
      p (homeomorphUnitSphereProd TubeE4 ⟨x,h⟩).1 := by
  have ha : ∀ᵐ ω ∂tubeSphereArea, p ω := by
    rw [sphere_area_probability_measure]
    exact Measure.ae_smul_measure h _
  have hp : ∀ᵐ y ∂polarMeasure, p y.1 := Measure.quasiMeasurePreserving_fst.ae ha
  rw [← restrict_compl_singleton (μ:=(volume : Measure TubeE4)) (0:TubeE4)]
  apply (ae_restrict_iff_subtype (measurableSet_singleton _).compl).mpr
  filter_upwards [polar_preserving.quasiMeasurePreserving.ae hp] with x hx _
  exact hx

def angularLinear (f : Data ℝ) : TubeAngularL2 →ₗ[ℂ] Data TubeE4 where
  toFun g := sphericalData g f
  map_add' g h := by
    apply Lp.ext
    filter_upwards [sphericalData_ae (g+h) f, sphericalData_ae g f, sphericalData_ae h f,
      Lp.coeFn_add (sphericalData g f) (sphericalData h f), direction_ae (Lp.coeFn_add g h)]
      with x h₁ h₂ h₃ h₄ h₅
    rw [h₁,h₄,Pi.add_apply,h₂,h₃]
    by_cases hx : x = 0
    · simp [sphericalLift,hx]
    simp only [sphericalLift,dite_eq_left hx,polarValue,h₅ hx,Pi.add_apply,add_mul]
  map_smul' c g := by
    change sphericalData (c • g) f = c • sphericalData g f
    apply Lp.ext
    filter_upwards [sphericalData_ae (c • g) f, sphericalData_ae g f,
      Lp.coeFn_smul c (sphericalData g f),direction_ae (Lp.coeFn_smul c g)]
      with x h₁ h₂ h₃ h₄
    rw [h₁,h₃,Pi.smul_apply,h₂]
    by_cases hx : x = 0
    · simp [sphericalLift,hx]
    simp only [sphericalLift,dite_eq_left hx,polarValue,h₄ hx,Pi.smul_apply,smul_eq_mul,mul_assoc]

def angularLift (f : Data ℝ) : TubeAngularL2 →L[ℂ] Data Four :=
  (Lp.compMeasurePreservingₗᵢ ℂ tubeEuclideanCoordinates.symm
    tubeEuclideanCoordinates.symm.measurePreserving).toContinuousLinearMap.comp
      ((angularLinear f).mkContinuous ‖f‖ fun g => (sphericalData_bound g f).trans_eq (mul_comm _ _))

theorem angularLift_apply (f : Data ℝ) (g : TubeAngularL2) :
    angularLift f g = cartesianLift g f := rfl

end Flandrin.OpposingTemporal.Stationary.Low
