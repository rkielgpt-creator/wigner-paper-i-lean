module
public import WignerOpposingTubeEnergyShellDot
public import OpposingTemporalKernel
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

@[expose] public section

/-! Common fixed-g transfer from the author's temporal L² estimate to
the exact squared radial scalar estimate. Both interval measures are
the same Lebesgue comap, not probability normalizations. Continuous
radial test inputs are mapped to the author's Lp without changing the
integrals. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set MeasureTheory Filter
open Flandrin.OpposingTemporal Flandrin.OpposingCutoff
open scoped InnerProductSpace ComplexConjugate
attribute [local instance] Measure.Subtype.measureSpace

theorem tube_energy_measure_author_dot (a b : ℝ) :
    (volume : Measure (Icc a b))=tubeEnergyMeasure a b := rfl

/-- Genuine norm-square equality on the author's L² interval. -/
theorem tube_energy_norm_sq_dot {a b : ℝ} (f : energy a b) :
    ‖f‖^2=∫ w : Icc a b,‖f w‖^2 ∂tubeEnergyMeasure a b := by
  have h := L2.inner_def (𝕜:=ℂ) f f
  simp_rw [inner_self_eq_norm_sq_to_K] at h
  norm_cast at h

/-- Transport an actual full-line temporal L² bound, supported in the
output energy shell, to the continuous-input squared estimate in the
physical fixed-g radial consumer. The proof only changes
representatives and uses equality of the interval comap measures. -/
theorem tube_ltwo_to_radial_square_dot {a b c d M : ℝ}
    {K : ℝ→ℝ→ℂ} (hM : 0≤M)
    (hS : ∀ t∉Icc c d,∀ w∈Icc a b,K t w=0)
    (hBound : ∀ f : energy a b,
      MemLp (applyKernel K f) 2 ∧ ltwo (applyKernel K f)≤M*‖f‖)
    (f : C(TubeEnergyInterval a b,ℂ)) :
    (∫ u : TubeEnergyInterval c d,
      ‖∫ v : TubeEnergyInterval a b,K u v*f v ∂tubeEnergyMeasure a b‖^2
        ∂tubeEnergyMeasure c d)≤
      M^2*(∫ v : TubeEnergyInterval a b,‖f v‖^2 ∂tubeEnergyMeasure a b) := by
  have : IsFiniteMeasureOnCompacts (volume : Measure (Icc a b)) :=
    IsFiniteMeasureOnCompacts.comap' (volume : Measure ℝ) continuous_subtypeVal
      (MeasurableEmbedding.subtypeVal measurableSet_Icc)
  let F : energy a b:=ContinuousMap.toLp (E:=ℂ) 2 (volume : Measure (Icc a b)) ℂ f
  have hF : (F : Icc a b→ℂ)=ᵐ[(volume : Measure (Icc a b))] f :=
    ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) volume f
  have he (u : ℝ) : (∫ v : TubeEnergyInterval a b,K u v*f v ∂tubeEnergyMeasure a b)=
      applyKernel K F u := by
    rw [applyKernel,←tube_energy_measure_author_dot]
    apply integral_congr_ae
    filter_upwards [hF] with v hv
    rw [hv]
  have hFs (u : ℝ) (hu : u∉Icc c d) : applyKernel K F u=0 := by
    unfold applyKernel
    have hk (w : Icc a b) : K u w=0:=hS u hu w w.property
    simp only [hk,zero_mul,integral_zero]
  have hn : ‖F‖^2=∫ v : TubeEnergyInterval a b,‖f v‖^2 ∂tubeEnergyMeasure a b := by
    rw [tube_energy_norm_sq_dot,←tube_energy_measure_author_dot]
    apply integral_congr_ae
    filter_upwards [hF] with v hv
    rw [hv]
  have hz : (∫ u : TubeEnergyInterval c d,‖applyKernel K F u‖^2 ∂tubeEnergyMeasure c d)=
      (ltwo (applyKernel K F))^2 := by
    rw [ltwo_sq,tubeEnergyMeasure]
    calc
      _ = (∫ u in Icc c d,‖applyKernel K F u‖^2) :=
        integral_subtype_comap (μ := (volume : Measure ℝ)) (s := Icc c d) measurableSet_Icc
          (fun u : ℝ => ‖applyKernel K F u‖^2)
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu=>by simp [hFs u hu])
  have h := (hBound F).2
  calc
    _ = (∫ u : TubeEnergyInterval c d,‖applyKernel K F u‖^2 ∂tubeEnergyMeasure c d) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun u=>by
        change ‖(∫ v : TubeEnergyInterval a b,K u v*f v ∂tubeEnergyMeasure a b)‖^2 =
          ‖applyKernel K F u‖^2
        exact congrArg (fun z : ℂ => ‖z‖^2) (he (u : ℝ)))
    _ = (ltwo (applyKernel K F))^2 := hz
    _ ≤ (M*‖F‖)^2 := by
      simp only [pow_two]
      exact mul_le_mul h h (ltwo_nonneg _) (mul_nonneg hM (norm_nonneg _))
    _ = _ := by rw [mul_pow,hn]

#print axioms tube_energy_measure_author_dot
#print axioms tube_energy_norm_sq_dot
#print axioms tube_ltwo_to_radial_square_dot
end Wigner.Opposing.Tube
end
