module
public import OpposingLowResidualWeight

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.InverseCutoff
open Flandrin.OpposingShell (Data dyadic dyadic_pos)
open scoped Real Interval ComplexConjugate
variable {B q : ℝ}

def translatedTime (e : ℝ) (p : ℝ × ℝ) := (p.1,p.2 - center (shearB e) p.1)

def timeStrip (e q B : ℝ) := translatedTime e ⁻¹' (Icc 0 (3*q) ×ˢ Icc (-B) B)

theorem translatedTime_preserving (e : ℝ) :
    MeasurePreserving (translatedTime e) volume volume := by
  rw [Measure.volume_eq_prod]
  refine MeasurePreserving.skew_product (g:=fun τ t => t-center (shearB e) τ)
    (MeasurePreserving.id volume) ?_ (ae_of_all _ ?_)
  · unfold Function.uncurry Wigner.Opposing.Tube.center
    fun_prop
  · intro τ
    simp only [sub_eq_add_neg]
    exact map_add_right_eq_self volume _

theorem timeStrip_volume (e : ℝ) (hq : 0 < q) (hB : 0 ≤ B) :
    MeasurableSet (timeStrip e q B) ∧ volume (timeStrip e q B) ≠ ⊤ ∧
      volume.real (timeStrip e q B) = 6*q*B := by
  have ht := translatedTime_preserving e
  have hm : MeasurableSet (Icc 0 (3*q) ×ˢ Icc (-B) B) :=
    measurableSet_Icc.prod measurableSet_Icc
  refine ⟨ht.measurable hm,?_⟩
  rw [measureReal_def,timeStrip,ht.measure_preimage hm.nullMeasurableSet,← measureReal_def]
  refine ⟨(isCompact_Icc.prod isCompact_Icc).measure_ne_top,?_⟩
  rw [Measure.volume_eq_prod,measureReal_prod_prod,
    Real.volume_real_Icc_of_le (by positivity : 0 ≤ 3*q),
    Real.volume_real_Icc_of_le (neg_le_self hB)]
  ring

end Flandrin.OpposingTemporal.Stationary.Low
