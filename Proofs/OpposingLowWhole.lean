module
public import OpposingLowDilation

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

open Flandrin.OpposingCutoff Flandrin.OpposingByParts
open scoped ComplexConjugate InnerProductSpace
attribute [local instance] Measure.Subtype.measureSpace
variable {a b C R S : ℝ} {G K : ℝ → ℝ → ℂ} {f : ℝ → ℂ}

theorem restrict_energy (a b : ℝ) (hf : MemLp f 2) :
    ∃ u : energy a b, ‖u‖ ≤ ltwo f ∧ ∀ᵐ x : Icc a b, u x = f x := by
  have hm : MemLp (fun x : Icc a b => f x) 2 :=
    (hf.restrict (Icc a b)).comp_measurePreserving (measurePreserving_subtypeVal measurableSet_Icc)
  let u := hm.toLp (fun x : Icc a b => f x)
  have hu : ∀ᵐ x : Icc a b, u x = f x := hm.coeFn_toLp
  refine ⟨u,?_,hu⟩
  have he : ⟪u,u⟫_ℂ = ((∫ x : Icc a b, ‖f x‖^2 : ℝ):ℂ) := by
    rw [L2.inner_def,← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    rw [hx,inner_self_eq_norm_sq_to_K]
    simp
  rw [inner_self_eq_norm_sq_to_K,integral_subtype measurableSet_Icc (fun x => ‖f x‖^2)] at he
  have h : ‖u‖^2 = ∫ x in Icc a b, ‖f x‖^2 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow]
    exact he
  apply le_of_sq_le_sq _ (ltwo_nonneg _)
  rw [h,ltwo_sq]
  exact integral_mono_measure Measure.restrict_le_self (ae_of_all _ (fun _ => sq_nonneg _))
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf)

theorem Bound.whole (hb : Bound a b K C) (hC : 0 ≤ C)
    (hz : ∀ U W, W ∉ Icc a b → K U W = 0) : WholeBound K C := by
  intro f hf
  obtain ⟨u,hu,he⟩ := restrict_energy a b hf
  have ha : applyKernel K u = energyAction K f := by
    funext U
    rw [applyKernel,energyAction,← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s:=Icc a b) (f:=fun W => K U W * f W) (fun W h => mul_eq_zero_of_left (hz U W h) _),
      ← integral_subtype measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx]
  rw [← ha]
  exact ⟨(hb u).1,(hb u).2.trans (mul_le_mul_of_nonneg_left hu hC)⟩

end Flandrin.OpposingTemporal.Stationary.Low
