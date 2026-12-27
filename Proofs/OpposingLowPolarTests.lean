module
public import OpposingLowSphereComplete

@[expose] public section

/-! Rectangular polar tests on a bounded energy interval. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Wigner.Opposing.Tube Filter Flandrin.OpposingShell
open OpposingCutoff.Small (Four)
open scoped InnerProductSpace Topology ENNReal

def fromPolar (p : SphereRadius) : Four :=
  tubeEuclideanCoordinates ((homeomorphUnitSphereProd TubeE4).symm p).val

theorem fromPolar_preserving : MeasurePreserving fromPolar polarMeasure volume := by
  have hu : MeasurePreserving (Subtype.val : ({(0:TubeE4)}ᶜ : Set TubeE4) → TubeE4)
      ((volume : Measure TubeE4).comap Subtype.val) volume :=
    ⟨measurable_subtypeVal,by
      rw [map_comap_subtypeVal (measurableSet_singleton _).compl,restrict_compl_singleton]⟩
  exact tubeEuclideanCoordinates.measurePreserving.comp
    (hu.comp (MeasurePreserving.symm (homeomorphUnitSphereProd TubeE4).toMeasurableEquiv
      polar_preserving))

theorem fromPolar_embedding : MeasurableEmbedding fromPolar :=
  tubeEuclideanCoordinates.toHomeomorph.measurableEmbedding.comp
    ((MeasurableEmbedding.subtypeVal (measurableSet_singleton _).compl).comp
      (homeomorphUnitSphereProd TubeE4).symm.measurableEmbedding)

theorem fromPolar_ae (g : TubeAngularL2) {F : ℝ → ℂ} (hm : Measurable F)
    (hf : MemLp F 2) :
    ∀ᵐ p ∂polarMeasure, cartesianLift g (hf.toLp F) (fromPolar p) = polarValue g F p := by
  let f := hf.toLp F
  have hu := sphericalLift_congr g (Lp.stronglyMeasurable f).measurable hm
    (Lp.memLp f) hf hf.coeFn_toLp
  have hp := fromPolar_preserving.quasiMeasurePreserving
  filter_upwards [hp.ae (cartesianLift_ae g f),hp.ae
    (tubeEuclideanCoordinates.symm.measurePreserving.quasiMeasurePreserving.ae hu)]
    with p h₁ h₂
  refine (h₁.trans h₂).trans ?_
  rw [fromPolar,LinearIsometryEquiv.symm_apply_apply]
  exact (congrFun (sphericalLift_comp g F) ((homeomorphUnitSphereProd TubeE4).symm p)).trans
    (congrArg (polarValue g F) ((homeomorphUnitSphereProd TubeE4).apply_symm_apply p))

def polarWeight (n : ℕ) (p : SphereRadius) : ℂ :=
  radialValue ((Ioc (0:ℝ) n).indicator fun _ => (1:ℂ)) p.2

def testEnergy (n : ℕ) (B : Set (Ioi (0:ℝ))) :=
  Ioc (0:ℝ) n ∩ Real.sqrt ⁻¹' (Subtype.val '' B)

theorem testEnergy_measurable (n : ℕ) {B : Set (Ioi (0:ℝ))} (hB : MeasurableSet B) :
    MeasurableSet (testEnergy n B) :=
  measurableSet_Ioc.inter <| Real.continuous_sqrt.measurable <|
    (MeasurableEmbedding.subtypeVal measurableSet_Ioi).measurableSet_image.mpr hB

theorem polar_rectangle (n : ℕ) {A : Set TubeSphere} {B : Set (Ioi (0:ℝ))}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∃ (g : TubeAngularL2) (f : Data ℝ), ∀ᵐ p ∂polarMeasure,
      cartesianLift g f (fromPolar p) = (A ×ˢ B).indicator (polarWeight n) p := by
  let g : TubeAngularL2 := indicatorConstLp 2 hA (measure_ne_top tubeSphereProb A) (1:ℂ)
  let F := (testEnergy n B).indicator fun _ => (1:ℂ)
  have hm : Measurable F := measurable_const.indicator (testEnergy_measurable n hB)
  have hμ : volume (testEnergy n B) ≠ ∞ :=
    ((measure_mono inter_subset_left).trans_lt (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)).ne
  have hf : MemLp F 2 := memLp_indicator_const 2
    (testEnergy_measurable n hB).nullMeasurableSet _ (Or.inr hμ)
  have ha : g =ᵐ[tubeSphereArea] A.indicator (fun _ => (1:ℂ)) := by
    rw [sphere_area_probability_measure]
    exact Measure.ae_smul_measure indicatorConstLp_coeFn _
  have hg : ∀ᵐ p ∂polarMeasure, g p.1 = A.indicator (fun _ => (1:ℂ)) p.1 :=
    Measure.quasiMeasurePreserving_fst.ae ha
  refine ⟨g,hf.toLp F,?_⟩
  filter_upwards [fromPolar_ae g hm hf,hg] with p hp hx
  rw [hp,polarValue,hx]
  have hb : ((p.2:ℝ)^2 ∈ testEnergy n B) ↔ ((p.2:ℝ)^2 ∈ Ioc (0:ℝ) n ∧ p.2 ∈ B) := by
    rw [testEnergy,mem_inter_iff,mem_preimage,Real.sqrt_sq p.2.property.le,
      Subtype.val_injective.mem_set_image]
  by_cases h₁ : p.1 ∈ A <;> by_cases h₂ : p.2 ∈ B <;>
    simp [polarWeight,radialValue,F,hb,indicator,mem_prod,h₁,h₂]

end Flandrin.OpposingTemporal.Stationary.Low
