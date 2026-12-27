module
public import OpposingLowRadialBound

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

open Flandrin.OpposingCutoff Flandrin.OpposingByParts
open scoped ComplexConjugate InnerProductSpace
attribute [local instance] Measure.Subtype.measureSpace
variable {a b C R S : ℝ} {G K : ℝ → ℝ → ℂ} {f : ℝ → ℂ}

def stretch (R : ℝ) (f : ℝ → ℂ) (x : ℝ) := (√R:ℂ)*f (R*x)

theorem stretch_mem (hR : 0 < R) (hf : MemLp f 2) : MemLp (stretch R f) 2 := by
  have hm : MemLp f 2 (Measure.map (fun x : ℝ => R • x) volume) := by
    rw [Measure.map_addHaar_smul volume hR.ne']
    exact hf.smul_measure ENNReal.ofReal_ne_top
  have hp := (memLp_map_measure_iff hm.aestronglyMeasurable
    (show AEMeasurable (fun x : ℝ => R • x) volume by fun_prop)).mp hm
  exact hp.const_mul (√R:ℂ)

theorem stretch_norm (hR : 0 < R) (f : ℝ → ℂ) : ltwo (stretch R f) = ltwo f := by
  apply (sq_eq_sq₀ (ltwo_nonneg _) (ltwo_nonneg _)).mp
  rw [ltwo_sq,ltwo_sq]
  simp only [stretch,norm_mul,mul_pow,Complex.norm_of_nonneg (sqrt_nonneg R),
    Real.sq_sqrt hR.le,integral_const_mul]
  rw [Measure.integral_comp_mul_left (fun x => ‖f x‖^2) R,
    abs_of_pos (inv_pos.mpr hR),smul_eq_mul,mul_inv_cancel_left₀ hR.ne']

def energyAction (G : ℝ → ℝ → ℂ) (f : ℝ → ℂ) (u : ℝ) :=
  ∫ v, G u v * f v

def WholeBound (G : ℝ → ℝ → ℂ) (C : ℝ) :=
  ∀ f : ℝ → ℂ, MemLp f 2 →
    MemLp (energyAction G f) 2 ∧ ltwo (energyAction G f) ≤ C * ltwo f

theorem energyAction_rescale (hR : 0 < R) (hS : 0 < S)
    (hk : ∀ U W, K U W = (√R:ℂ)*(√S:ℂ)*G (R*U) (S*W)) (f : ℝ → ℂ) :
    energyAction G f = stretch R⁻¹ (energyAction K (stretch S f)) := by
  funext u
  have he (W : ℝ) : K (R⁻¹*u) W * stretch S f W =
      ((√R:ℂ)*S)*(G u (S*W)*f (S*W)) := by
    rw [hk,stretch,mul_inv_cancel_left₀ hR.ne']
    have hs : (√S:ℂ)^2 = S := by rw [← Complex.ofReal_pow,Real.sq_sqrt hS.le]
    linear_combination (√R:ℂ) * G u (S*W) * f (S*W) * hs
  rw [stretch,energyAction]
  change _ = (√R⁻¹:ℂ)*(∫ W, K (R⁻¹*u) W * stretch S f W)
  simp_rw [he]
  rw [integral_const_mul,Measure.integral_comp_mul_left (fun v => G u v * f v) S,
    abs_of_pos (inv_pos.mpr hS),Complex.real_smul,Real.sqrt_inv,
    Complex.ofReal_inv,Complex.ofReal_inv]
  have hn : (√R:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hm : (S:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS.ne'
  field_simp

theorem WholeBound.rescale (h : WholeBound K C) (hR : 0 < R) (hS : 0 < S)
    (hk : ∀ U W, K U W = (√R:ℂ)*(√S:ℂ)*G (R*U) (S*W)) :
    WholeBound G C := by
  intro f hf
  rw [energyAction_rescale hR hS hk]
  obtain ⟨hm,hn⟩ := h _ (stretch_mem hS hf)
  rw [stretch_norm hS] at hn
  exact ⟨stretch_mem (inv_pos.mpr hR) hm,(stretch_norm (inv_pos.mpr hR) _).le.trans hn⟩

end Flandrin.OpposingTemporal.Stationary.Low
