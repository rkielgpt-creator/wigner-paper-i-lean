module
public import OpposingCompMode

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low.Comparable
open MeasureTheory Real Set Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell Flandrin.OpposingCutoff
open scoped ContDiff Interval Topology ComplexConjugate InnerProductSpace

open Filter
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasureSpace X] [OpensMeasurableSpace X]
variable {Y : Type} [MetricSpace Y] [ProperSpace Y]
variable {w : X → ℂ} {n κ : ℝ}

theorem weighted_int {F : X → ℂ} (h : Continuous F) (hw : Integrable w) :
    Integrable (fun x => F x*w x) := by
  obtain ⟨c,hc⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
  exact hw.bdd_mul h.aestronglyMeasurable (c:=c) (ae_of_all _ fun x => hc x (mem_univ _))

theorem weighted_cont {F : Y → X → ℂ} (h : Continuous (Function.uncurry F)) (hw : Integrable w) :
    Continuous (fun y => ∫ x, F y x*w x) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨c,hc⟩ := ((isCompact_closedBall t 1).prod isCompact_univ).exists_bound_of_continuousOn
    h.continuousOn
  refine continuousAt_of_dominated (F:=fun y x => F y x*w x)
    (Eventually.of_forall fun y => (weighted_int
      (h.comp (continuous_const.prodMk continuous_id)) hw).aestronglyMeasurable)
    ?_ (hw.norm.const_mul c) ?_
  · filter_upwards [Metric.closedBall_mem_nhds t zero_lt_one] with y hy
    exact ae_of_all _ fun x => (norm_mul _ _).trans_le
      (mul_le_mul_of_nonneg_right (hc (y,x) ⟨hy,mem_univ _⟩) (norm_nonneg _))
  · exact ae_of_all _ fun x => ((h.comp (continuous_id.prodMk continuous_const)).mul
      continuous_const).continuousAt

variable {F A B : ℝ → X → ℂ}

theorem weighted_deriv (hF : Continuous (Function.uncurry F))
    (hA : Continuous (Function.uncurry A)) (hw : Integrable w)
    (hd : ∀ y x, HasDerivAt (fun t => A t x)
      ((κ:ℂ)*(sin y:ℂ)*F y x - (n:ℂ)*Complex.I*A y x) y) (t : ℝ) :
    HasDerivAt (fun y => ∫ x, A y x*w x)
      ((κ:ℂ)*(sin t:ℂ)*(∫ x, F t x*w x) - (n:ℂ)*Complex.I*(∫ x, A t x*w x)) t := by
  let D (y : ℝ) (x : X) := (κ:ℂ)*(sin y:ℂ)*F y x - (n:ℂ)*Complex.I*A y x
  have hc : Continuous (Function.uncurry D) := by
    exact ((continuous_const.mul (Complex.continuous_ofReal.comp
      (Real.continuous_sin.comp continuous_fst))).mul hF).sub (continuous_const.mul hA)
  obtain ⟨c,hc'⟩ := ((isCompact_closedBall t 1).prod isCompact_univ).exists_bound_of_continuousOn
    hc.continuousOn
  have hi (y : ℝ) : Integrable (fun x => A y x*w x) :=
    weighted_int (hA.comp (continuous_const.prodMk continuous_id)) hw
  have hi' (y : ℝ) : Integrable (fun x => F y x*w x) :=
    weighted_int (hF.comp (continuous_const.prodMk continuous_id)) hw
  have he : HasDerivAt (fun y => ∫ x, A y x*w x) (∫ x, D t x*w x) t := by
    apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F:=fun y x => A y x*w x) (F':=fun y x => D y x*w x)
      (Metric.closedBall_mem_nhds t zero_lt_one)
      (Eventually.of_forall fun y => (hi y).aestronglyMeasurable) (hi t)
      (weighted_int (hc.comp (continuous_const.prodMk continuous_id)) hw).aestronglyMeasurable
      _ (hw.norm.const_mul c) _).2
    · exact ae_of_all _ fun x y hy => (norm_mul _ _).trans_le
        (mul_le_mul_of_nonneg_right (hc' (y,x) ⟨hy,mem_univ _⟩) (norm_nonneg _))
    · exact ae_of_all _ fun x y _ => (hd y x).mul_const _
  convert he using 1
  have hx (x : X) : D t x*w x =
      (κ:ℂ)*(sin t:ℂ)*(F t x*w x) - (n:ℂ)*Complex.I*(A t x*w x) := by
    unfold D
    ring
  simp_rw [hx]
  rw [integral_sub ((hi' t).const_mul _) ((hi t).const_mul _),integral_const_mul,integral_const_mul]

theorem pass (hF : Continuous (Function.uncurry F)) (hA : Continuous (Function.uncurry A))
    (hB : Continuous (Function.uncurry B)) (hw : Integrable w)
    (hd : ∀ x, Mode n κ (fun y => F y x) (fun y => A y x) (fun y => B y x)) :
    Mode n κ (fun y => ∫ x, F y x*w x) (fun y => ∫ x, A y x*w x)
      (fun y => ∫ x, B y x*w x) := by
  refine ⟨weighted_cont hF hw,weighted_cont hA hw,weighted_cont hB hw,?_,
    weighted_deriv hF hA hw (fun y x => (hd x).raise y),
    weighted_deriv hB hF hw (fun y x => (hd x).lower y)⟩
  exact integral_congr_ae (ae_of_all _ fun x => congrArg (· * w x) (hd x).close)

end Flandrin.OpposingTemporal.Stationary.Low.Comparable

