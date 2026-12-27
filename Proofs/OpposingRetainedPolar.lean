module
public import OpposingRetainedCartesian
public import OpposingLowSphericalLift

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin.OpposingTemporal.Stationary.Low
open scoped ENNReal

abbrev RetainedRadius := Ioi (0:ℝ)

/-- From radius and unit direction into the four scalar positions of
the Weyl tensor, in the coordinates used by the angular projections. -/
def retainedPosition (p : RetainedRadius × TubeSphere) : Fin 4 → ℝ :=
  WithLp.ofLp (tubeEuclideanCoordinates
    (((homeomorphUnitSphereProd TubeE4).symm p.swap).val))

theorem retained_position_preserving :
    MeasurePreserving retainedPosition ((Measure.volumeIoiPow 3).prod tubeSphereArea) volume := by
  have hs := measurePreserving_subtypeVal (μa:=volume) (measurableSet_singleton (0:TubeE4)).compl
  rw [restrict_compl_singleton] at hs
  have hp := MeasurePreserving.symm (homeomorphUnitSphereProd TubeE4).toMeasurableEquiv
    polar_preserving
  exact (PiLp.volume_preserving_ofLp (Fin 4)).comp
    (tubeEuclideanCoordinates.measurePreserving.comp
      (hs.comp (hp.comp Measure.measurePreserving_swap)))

theorem retained_position_cartesian (r : RetainedRadius) (x : TubeSphere) :
    tubeCartesian (retainedPosition (r,x)) = (r:ℝ) • (x:TubeE4) := by
  simp [tubeCartesian,retainedPosition,homeomorphUnitSphereProd_symm_apply_coe]

theorem retained_position_lift (g : TubeAngularL2) (f : ℝ → ℂ)
    (r : RetainedRadius) (x : TubeSphere) :
    sphericalLift g f (tubeCartesian (retainedPosition (r,x))) = g x * radialValue f r := by
  let p := (homeomorphUnitSphereProd TubeE4).symm (x,r)
  have h : tubeCartesian (retainedPosition (r,x)) = p.val := by
    unfold tubeCartesian retainedPosition
    exact tubeEuclideanCoordinates.symm_apply_apply _
  rw [h,congrFun (sphericalLift_comp g f) p,Function.comp_apply]
  unfold p
  rw [Homeomorph.apply_symm_apply]
  rfl

/-- Push both variables of an integrable Cartesian pair to radial
variables, ordering the two angular integrations innermost. -/
theorem retained_polar_pair {F : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℂ}
    (hi : Integrable F (volume.prod volume)) :
    (∫ x, ∫ y, F (x,y)) =
      ∫ r, ∫ s, ∫ x, ∫ y, F (retainedPosition (r,x),retainedPosition (s,y))
        ∂tubeSphereArea ∂tubeSphereArea ∂Measure.volumeIoiPow 3 ∂Measure.volumeIoiPow 3 := by
  let μ := Measure.volumeIoiPow 3
  let ν := tubeSphereArea
  let M := μ.prod ν
  let J := Prod.map retainedPosition retainedPosition
  have hm : MeasurePreserving J (M.prod M) (volume.prod volume) :=
    retained_position_preserving.prod retained_position_preserving
  have hj := hm.integrable_comp_of_integrable hi
  have hx := hi.aestronglyMeasurable
  rw [← hm.map_eq] at hx
  rw [← integral_prod _ hi,← hm.map_eq,integral_map hm.measurable.aemeasurable hx]
  have h₁ := measurePreserving_prodAssoc μ ν M
  have h₂ := measurePreserving_prodAssoc ν μ ν
  have h₁s := MeasurePreserving.symm _ h₁
  have hk := h₁s.integrable_comp_of_integrable hj
  refine (h₁s.integral_comp' (F ∘ J)).symm.trans ((integral_prod _ hk).trans ?_)
  apply integral_congr_ae
  filter_upwards [hk.prod_right_ae] with r hr
  have hh := h₂.integrable_comp_of_integrable hr
  exact (h₂.integral_comp' _).symm.trans ((integral_prod _ hh).trans
    (integral_prod_symm _ hh.integral_prod_left))

#print axioms retained_position_preserving
#print axioms retained_position_cartesian
#print axioms retained_position_lift
#print axioms retained_polar_pair
end Wigner.Opposing.Tube
