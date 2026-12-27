module
public import OpposingLowPolarL2

@[expose] public section

/-! A bounded linear lift from radial Lebesgue energy to the actual
four-dimensional Cartesian space. The negative energy half-line is
discarded and the angular factor is measured in probability norm. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open Real Set MeasureTheory Wigner.Opposing.Tube Flandrin.OpposingShell

theorem spherical_toLp_sq (g : TubeAngularL2) {f : ℝ → ℂ}
    (hm : Measurable f) (hf : MemLp f 2) :
    ‖(sphericalLift_mem g hm hf).toLp _‖^2 = ‖g‖^2 * ∫ u in Ioi (0:ℝ), ‖f u‖^2 := by
  rw [space_sq,← sphericalLift_sq]
  apply integral_congr_ae
  filter_upwards [(sphericalLift_mem g hm hf).coeFn_toLp] with x hx
  rw [hx]

theorem sphericalLift_congr (g : TubeAngularL2) {f f' : ℝ → ℂ}
    (hm : Measurable f) (hm' : Measurable f') (hf : MemLp f 2) (hf' : MemLp f' 2)
    (he : f =ᵐ[volume] f') : sphericalLift g f =ᵐ[volume] sphericalLift g f' := by
  have hh := sphericalLift_mem g (hm.sub hm') (hf.sub hf')
  have hn : (∫ u in Ioi (0:ℝ), ‖(f-f') u‖^2) = 0 := by
    have hv : ∀ᵐ u ∂volume.restrict (Ioi (0:ℝ)), ‖(f-f') u‖^2 = (0:ℝ) := by
      filter_upwards [he.filter_mono (ae_mono Measure.restrict_le_self)] with u hu
      simp [hu]
    rw [integral_congr_ae hv,integral_zero]
  have hz : hh.toLp _ = 0 := by
    apply norm_eq_zero.mp
    have h := spherical_toLp_sq g (hm.sub hm') (hf.sub hf')
    rw [hn,mul_zero] at h
    exact sq_eq_zero_iff.mp h
  have ha := hh.coeFn_toLp
  rw [hz] at ha
  filter_upwards [ha,Lp.coeFn_zero ℂ 2 (volume : Measure TubeE4)] with x hx hx'
  have he' : sphericalLift g f x - sphericalLift g f' x = sphericalLift g (f-f') x := by
    unfold sphericalLift
    split
    · simp only [polarValue,radialValue,Pi.sub_apply,sub_div,mul_sub]
    · simp
  exact sub_eq_zero.mp (he'.trans (hx.symm.trans hx'))

def sphericalData (g : TubeAngularL2) (f : Data ℝ) : Data TubeE4 :=
  (sphericalLift_mem g (Lp.stronglyMeasurable f).measurable (Lp.memLp f)).toLp _

theorem sphericalData_ae (g : TubeAngularL2) (f : Data ℝ) :
    (sphericalData g f : TubeE4 → ℂ) =ᵐ[volume] sphericalLift g f :=
  (sphericalLift_mem g (Lp.stronglyMeasurable f).measurable (Lp.memLp f)).coeFn_toLp

theorem sphericalData_bound (g : TubeAngularL2) (f : Data ℝ) :
    ‖sphericalData g f‖ ≤ ‖g‖*‖f‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  unfold sphericalData
  rw [spherical_toLp_sq g (Lp.stronglyMeasurable f).measurable (Lp.memLp f),mul_pow,space_sq f]
  exact mul_le_mul_of_nonneg_left (integral_mono_measure Measure.restrict_le_self
    (ae_of_all _ (fun _ => sq_nonneg _)) (space_integrable f)) (sq_nonneg _)

def sphericalLinear (g : TubeAngularL2) : Data ℝ →ₗ[ℂ] Data TubeE4 where
  toFun := sphericalData g
  map_add' f h := by
    apply Lp.ext
    have hh := sphericalLift_congr g (Lp.stronglyMeasurable (f+h)).measurable
      ((Lp.stronglyMeasurable f).measurable.add (Lp.stronglyMeasurable h).measurable)
      (Lp.memLp (f+h)) ((Lp.memLp f).add (Lp.memLp h)) (Lp.coeFn_add f h)
    filter_upwards [sphericalData_ae g (f+h),hh,sphericalData_ae g f,sphericalData_ae g h,
      Lp.coeFn_add (sphericalData g f) (sphericalData g h)] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁,h₂,h₅,Pi.add_apply,h₃,h₄]
    unfold sphericalLift
    split
    · simp only [polarValue,radialValue,Pi.add_apply,add_div,mul_add]
    · simp
  map_smul' c f := by
    change sphericalData g (c • f) = c • sphericalData g f
    apply Lp.ext
    have hh := sphericalLift_congr g (Lp.stronglyMeasurable (c • f)).measurable
      (measurable_const.smul (Lp.stronglyMeasurable f).measurable)
      (Lp.memLp (c • f)) ((Lp.memLp f).const_smul c) (Lp.coeFn_smul c f)
    filter_upwards [sphericalData_ae g (c • f),hh,sphericalData_ae g f,
      Lp.coeFn_smul c (sphericalData g f)] with x h₁ h₂ h₃ h₄
    rw [h₁,h₂,h₄,Pi.smul_apply,h₃]
    unfold sphericalLift
    split
    · simp only [polarValue,radialValue,Pi.mul_apply,smul_eq_mul]
      ring
    · simp

def cartesianLift (g : TubeAngularL2) : Data ℝ →L[ℂ] Data (EuclideanSpace ℝ (Fin 4)) :=
  (Lp.compMeasurePreservingₗᵢ ℂ tubeEuclideanCoordinates.symm
    tubeEuclideanCoordinates.symm.measurePreserving).toContinuousLinearMap.comp
      ((sphericalLinear g).mkContinuous ‖g‖ (sphericalData_bound g))

theorem cartesianLift_norm (g : TubeAngularL2) : ‖cartesianLift g‖ ≤ ‖g‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) ?_
  intro f
  change ‖Lp.compMeasurePreserving _ tubeEuclideanCoordinates.symm.measurePreserving
    (sphericalData g f)‖ ≤ _
  rw [Lp.norm_compMeasurePreserving]
  exact sphericalData_bound g f

theorem cartesianLift_sq (g : TubeAngularL2) (f : Data ℝ) :
    ‖cartesianLift g f‖^2 = ‖g‖^2 * ∫ u in Ioi (0:ℝ), ‖f u‖^2 := by
  change ‖Lp.compMeasurePreserving _ tubeEuclideanCoordinates.symm.measurePreserving
    (sphericalData g f)‖^2 = _
  rw [Lp.norm_compMeasurePreserving]
  exact spherical_toLp_sq g (Lp.stronglyMeasurable f).measurable (Lp.memLp f)

end Flandrin.OpposingTemporal.Stationary.Low
