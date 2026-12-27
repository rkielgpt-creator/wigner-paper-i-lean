module
public import OpposingCenterSlice

@[expose] public section
noncomputable section
namespace Flandrin.OpposingCenter.Pure
open MeasureTheory Set Real InverseCutoff OpposingGlobal Wigner.Opposing.Tube

def strip (b σ L u v : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc u v ∧ (p.2 - center b p.1) / σ ∈ Icc (-L) L}

theorem strip_measurable (b σ L u v : ℝ) : MeasurableSet (strip b σ L u v) := by
  have h : Continuous (fun p : ℝ × ℝ => (p.2 - center b p.1) / σ) := by
    unfold Wigner.Opposing.Tube.center; fun_prop
  exact (measurable_fst measurableSet_Icc).inter (h.measurable measurableSet_Icc)

def chart (b σ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1,time b σ p.1 p.2)

theorem chart_continuous (b σ : ℝ) : Continuous (chart b σ) := by
  unfold chart time Wigner.Opposing.Tube.center
  fun_prop

theorem center_substitution {b σ L u v : ℝ} (hσ : 0 < σ)
    (T : ℝ × ℝ → PhysOp 4) (hi : Integrable T) :
    (∫ p in strip b σ L u v, T p) =
      ∫ τ in Icc u v, σ • ∫ h in Icc (-L) L, T (chart b σ (τ,h)) := by
  let S := strip b σ L u v
  let F := S.indicator T
  have hF : Integrable F (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact hi.indicator (strip_measurable _ _ _ _ _)
  rw [← integral_indicator (strip_measurable _ _ _ _ _),Measure.volume_eq_prod,
    integral_prod _ hF,← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (ae_of_all _ fun τ => ?_)
  have he : (∫ t, F (τ,t)) = σ • ∫ h, F (chart b σ (τ,h)) := by
    have eq := Measure.integral_comp_mul_left (fun z : ℝ => F (τ,center b τ + z)) σ
    change _ = σ • ∫ h, F (τ,center b τ + σ*h)
    rw [eq,integral_add_left_eq_self (fun t : ℝ => F (τ,t)),abs_of_pos (inv_pos.mpr hσ),
      smul_smul,mul_inv_cancel₀ hσ.ne',one_smul]
  change (∫ t, F (τ,t)) = _
  rw [he]
  by_cases hτ : τ ∈ Icc u v
  · rw [indicator_of_mem hτ,← integral_indicator measurableSet_Icc]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun h => ?_)
    have hh : chart b σ (τ,h) ∈ S ↔ h ∈ Icc (-L) L := by
      simp [S,strip,chart,time,hτ.1,hτ.2,mul_div_cancel_left₀ _ hσ.ne']
    by_cases hu : h ∈ Icc (-L) L
    · rw [indicator_of_mem hu]; exact indicator_of_mem (hh.mpr hu) T
    · rw [indicator_of_notMem hu]; exact indicator_of_notMem (mt hh.mp hu) T
  · rw [indicator_of_notMem hτ]
    have hz (h : ℝ) : F (chart b σ (τ,h)) = 0 :=
      indicator_of_notMem (fun hh : chart b σ (τ,h) ∈ S => hτ hh.1) T
    simp only [hz,integral_zero]
    ext1 f
    change σ • (0 : PhysicalH 4) = (0 : PhysicalH 4)
    simp

#print axioms center_substitution
end Flandrin.OpposingCenter.Pure
