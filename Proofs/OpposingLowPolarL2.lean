module
public import OpposingLowRadialL2

@[expose] public section

/-! Product coordinates for L² functions with an angular factor.
The probability-sphere convention contributes 2π², which cancels
the normalization of the change from radius to energy. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open Real Set MeasureTheory Wigner.Opposing.Tube Flandrin.OpposingShell
open scoped ContDiff Interval Topology ENNReal

abbrev SphereRadius := TubeSphere × Ioi (0:ℝ)

def polarMeasure := tubeSphereArea.prod (.volumeIoiPow 3)

def polarValue (g : TubeAngularL2) (f : ℝ → ℂ) (p : SphereRadius) :=
  g p.1 * radialValue f p.2

theorem angular_sq_integrable (g : TubeAngularL2) :
    Integrable (fun x => ‖g x‖^2) tubeSphereArea := by
  rw [sphere_area_probability_measure]
  exact (space_integrable g).smul_measure ENNReal.ofReal_ne_top

theorem angular_sq_integral (g : TubeAngularL2) :
    (∫ x, ‖g x‖^2 ∂tubeSphereArea) = 2*Real.pi^2*‖g‖^2 := by
  rw [sphere_area_probability_measure,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul,space_sq g]

theorem polar_sq_integrable (g : TubeAngularL2) {f : ℝ → ℂ} (hf : MemLp f 2) :
    Integrable (fun p => ‖polarValue g f p‖^2) polarMeasure := by
  simp only [polarValue,norm_mul,mul_pow]
  exact (angular_sq_integrable g).mul_prod (radial_sq_integrable hf)

theorem polar_sq_integral (g : TubeAngularL2) (f : ℝ → ℂ) :
    (∫ p, ‖polarValue g f p‖^2 ∂polarMeasure) = ‖g‖^2 * ∫ u in Ioi (0:ℝ), ‖f u‖^2 := by
  simp only [polarMeasure,polarValue,norm_mul,mul_pow]
  rw [integral_prod_mul (fun x => ‖g x‖^2) (fun r : Ioi (0:ℝ) => ‖radialValue f r‖^2),
    angular_sq_integral,radial_sq_integral]
  field_simp

theorem polar_preserving :
    MeasurePreserving (homeomorphUnitSphereProd TubeE4)
      ((volume : Measure TubeE4).comap (↑)) polarMeasure := by
  have h := (volume : Measure TubeE4).measurePreserving_homeomorphUnitSphereProd
  rw [tubeE4_finrank] at h
  exact h

def sphericalLift (g : TubeAngularL2) (f : ℝ → ℂ) (x : TubeE4) :=
  if hx : x ≠ 0 then polarValue g f (homeomorphUnitSphereProd TubeE4 ⟨x,hx⟩) else 0

theorem sphericalLift_comp (g : TubeAngularL2) (f : ℝ → ℂ) :
    (fun x : ({(0:TubeE4)}ᶜ : Set TubeE4) => sphericalLift g f x) =
      (polarValue g f) ∘ (homeomorphUnitSphereProd TubeE4) := by
  funext x
  exact dite_eq_left (show x.val ≠ 0 from x.property)

theorem sphericalLift_measurable (g : TubeAngularL2) {f : ℝ → ℂ} (hf : Measurable f) :
    Measurable (sphericalLift g f) := by
  apply measurable_of_measurable_on_compl_singleton (0:TubeE4)
  change Measurable (fun x : ({(0:TubeE4)}ᶜ : Set TubeE4) => sphericalLift g f x)
  rw [sphericalLift_comp]
  refine Measurable.comp ?_ (homeomorphUnitSphereProd TubeE4).measurable
  have hg := (Lp.stronglyMeasurable g).measurable
  unfold polarValue radialValue
  fun_prop

theorem sphericalLift_mem (g : TubeAngularL2) {f : ℝ → ℂ}
    (hm : Measurable f) (hf : MemLp f 2) : MemLp (sphericalLift g f) 2 := by
  rw [memLp_two_iff_integrable_sq_norm (sphericalLift_measurable g hm).aestronglyMeasurable]
  rw [← restrict_compl_singleton (μ:=volume) (0:TubeE4),← IntegrableOn,
    integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
  have he := (polar_preserving.integrable_comp_emb
    (g:=fun p => ‖polarValue g f p‖^2)
    (homeomorphUnitSphereProd TubeE4).measurableEmbedding).mpr (polar_sq_integrable g hf)
  apply he.congr
  filter_upwards with x
  exact congrArg (fun x : ℂ => ‖x‖^2) (congrFun (sphericalLift_comp g f) x).symm

theorem sphericalLift_sq (g : TubeAngularL2) (f : ℝ → ℂ) :
    (∫ x, ‖sphericalLift g f x‖^2) = ‖g‖^2 * ∫ u in Ioi (0:ℝ), ‖f u‖^2 := by
  rw [← polar_sq_integral,← polar_preserving.integral_comp
    (homeomorphUnitSphereProd TubeE4).measurableEmbedding]
  have he := integral_subtype_comap (μ:=volume) (measurableSet_singleton (0:TubeE4)).compl
    (fun x => ‖sphericalLift g f x‖^2)
  rw [restrict_compl_singleton] at he
  rw [← he]
  apply integral_congr_ae
  filter_upwards with x
  exact congrArg (fun x : ℂ => ‖x‖^2) (congrFun (sphericalLift_comp g f) x)

end Flandrin.OpposingTemporal.Stationary.Low
