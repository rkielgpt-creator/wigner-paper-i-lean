module
public import OpposingLowResonantBound

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

open Flandrin.OpposingCutoff Flandrin.OpposingByParts
open scoped ComplexConjugate InnerProductSpace
attribute [local instance] Measure.Subtype.measureSpace
variable {a b c d C : ℝ} {F : ℝ → ℝ → ℝ → ℂ}

abbrev Circle := Icc 0 (2*Real.pi)

theorem interval_volume (a b : ℝ) :
    IsFiniteMeasureOnCompacts (volume : Measure (Icc a b)) :=
  IsFiniteMeasureOnCompacts.comap' (volume : Measure ℝ) continuous_subtypeVal
    (MeasurableEmbedding.subtypeVal measurableSet_Icc)

attribute [local instance] interval_volume

theorem circle_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    (∫ θ : Circle, f θ) = ∫ θ in 0..2*Real.pi, f θ := by
  rw [integral_subtype measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (by positivity)]

theorem circle_length : (∫ _ : Circle, (1:ℝ)) = 2*Real.pi := by
  rw [circle_integral (fun _ : ℝ => (1:ℝ)),intervalIntegral.integral_const]
  simp

theorem circle_cs {f : Circle → ℂ} (hf : Continuous f) :
    ‖∫ θ, f θ‖^2 ≤ (2*Real.pi) * ∫ θ, ‖f θ‖^2 := by
  have hu : MemLp (fun _ : Circle => (1:ℝ)) (ENNReal.ofReal 2) := memLp_const _
  have hv : MemLp (fun θ => ‖f θ‖) (ENNReal.ofReal 2) :=
    hf.norm.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ fun _ => zero_le_one) (ae_of_all _ fun _ => norm_nonneg _) hu hv
  have hi : (∫ θ, ‖f θ‖) ≤ √(2*Real.pi)*√(∫ θ, ‖f θ‖^2) := by
    simpa only [one_mul,one_pow,one_rpow,circle_length,Real.sqrt_eq_rpow,Real.rpow_ofNat] using h
  have hn := pow_le_pow_left₀ (norm_nonneg _) ((norm_integral_le_integral_norm f).trans hi) 2
  rwa [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 2*Real.pi),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hn

def angleIntegral (F : ℝ → ℝ → ℝ → ℂ) (U W : ℝ) :=
  ∫ θ : Circle, F θ U W

def angularMean (F : ℝ → ℝ → ℝ → ℂ) (U W : ℝ) :=
  ((2*Real.pi:ℝ):ℂ)⁻¹ * ∫ θ in 0..2*Real.pi, F θ U W

def jointly (F : ℝ → ℝ → ℝ → ℂ) := Continuous (fun p : Physical => F p.1 p.2.1 p.2.2)

theorem jointly.swap (h : jointly F) (u : energy a b) (U : ℝ) :
    applyKernel (angleIntegral F) u U = ∫ θ : Circle, applyKernel (F θ) u U := by
  have hf : Continuous (fun p : Icc a b × Circle => F p.2 U p.1) :=
    h.comp (show Continuous (fun p : Icc a b × Circle => ((p.2:ℝ),U,(p.1:ℝ))) by fun_prop)
  obtain ⟨M,hm⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hu : Integrable (fun p : Icc a b × Circle => u p.1) (volume.prod volume) :=
    ((Lp.memLp u).integrable (by norm_num)).comp_fst _
  have hi := hu.bdd_mul hf.aestronglyMeasurable (c:=M) (ae_of_all _ fun x => hm x (mem_univ _))
  unfold applyKernel angleIntegral
  simp_rw [← integral_mul_const]
  exact integral_integral_swap hi

end Flandrin.OpposingTemporal.Stationary.Low
