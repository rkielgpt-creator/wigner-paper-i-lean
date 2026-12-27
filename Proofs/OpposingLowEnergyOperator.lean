module
public import OpposingLowLiteralPhysical
public import OpposingShellLeft

@[expose] public section

/-! Realize the physical radial integral as a bounded operator on L²(ℝ),
including localization to the actual input and output energy windows. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingCutoff Flandrin.OpposingShell
open scoped ContDiff Interval Topology

variable {a b c d r e δ μ δ₀ L C S : ℝ} {s : Params} {χ : ℝ → ℂ} {H : VAmplitude}
variable {G : ℝ → ℝ → ℂ} {A : Operator ℝ}

def Represents (G : ℝ → ℝ → ℂ) (A : Operator ℝ) :=
  ∀ f : Data ℝ, ∀ᵐ u : ℝ, A f u = energyAction G f u

theorem Represents.unique {B : Operator ℝ} (h : Represents G A) (k : Represents G B) :
    A = B := by
  ext f : 1
  apply Lp.ext
  filter_upwards [h f,k f] with u hu hv
  rw [hu,hv]

theorem Represents.norm_le (h : Represents G A) (hb : WholeBound G C) (hC : 0 ≤ C) :
    ‖A‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC ?_
  intro f
  obtain ⟨hf,hle⟩ := hb f (Lp.memLp f)
  have he : A f = hf.toLp _ := by
    apply Lp.ext
    filter_upwards [h f,hf.coeFn_toLp] with u hu hv
    rw [hu,hv]
  rw [he,← ltwo_toLp hf]
  rw [ltwo_toLp (Lp.memLp f),Lp.toLp_coeFn] at hle
  exact hle

theorem WholeBound.operator_exists (hb : WholeBound G C)
    (hc : Continuous (Function.uncurry G))
    (hz : ∀ u v, v ∉ Icc a b → G u v = 0) :
    ∃ A, Represents G A := by
  have hi (f : Data ℝ) (u : ℝ) : Integrable (fun v => G u v * f v) := by
    have hu : Continuous (G u) :=
      hc.comp (show Continuous (fun v : ℝ => (u,v)) by fun_prop)
    have hs : HasCompactSupport (G u) := HasCompactSupport.intro isCompact_Icc (hz u)
    have hm : MemLp (G u) 2 := hu.memLp_of_hasCompactSupport hs
    exact hm.integrable_mul (Lp.memLp f)
  let T (f : Data ℝ) : Data ℝ := (hb f (Lp.memLp f)).1.toLp _
  have ht (f : Data ℝ) : ∀ᵐ u, T f u = energyAction G f u :=
    (hb f (Lp.memLp f)).1.coeFn_toLp
  have hadd (f g : Data ℝ) : T (f+g) = T f + T g := by
    apply Lp.ext
    filter_upwards [ht (f+g),Lp.coeFn_add (T f) (T g),ht f,ht g] with u h₁ h₂ h₃ h₄
    rw [h₁,h₂,Pi.add_apply,h₃,h₄,energyAction,energyAction,energyAction,
      ← integral_add (hi f u) (hi g u)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add f g] with v hv
    rw [hv,Pi.add_apply,mul_add]
  have hsmul (t : ℂ) (f : Data ℝ) : T (t • f) = t • T f := by
    apply Lp.ext
    filter_upwards [ht (t • f),Lp.coeFn_smul t (T f),ht f] with u h₁ h₂ h₃
    rw [h₁,h₂,Pi.smul_apply,h₃,energyAction,energyAction,← integral_smul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul t f] with v hv
    rw [hv,Pi.smul_apply,mul_smul_comm]
  have hn (f : Data ℝ) : ‖T f‖ ≤ C * ‖f‖ := by
    have hx := (hb f (Lp.memLp f)).2
    rw [ltwo_toLp (Lp.memLp f),Lp.toLp_coeFn,ltwo_toLp (hb f (Lp.memLp f)).1] at hx
    exact hx
  exact ⟨LinearMap.mkContinuous (⟨⟨T,hadd⟩,hsmul⟩ : Data ℝ →ₗ[ℂ] Data ℝ) C hn,ht⟩

def energyWindow (a b S : ℝ) : Symbol ℝ where
  value := (Icc (S*a) (S*b)).indicator (fun _ => (1:ℂ))
  measurable := measurable_const.indicator measurableSet_Icc
  bound v := by by_cases h : v ∈ Icc (S*a) (S*b) <;> simp [h]

theorem Represents.window_input (h : Represents G A)
    (hz : ∀ u v, v ∉ Icc (S*a) (S*b) → G u v = 0) :
    A.comp (posOp (energyWindow a b S)) = A := by
  ext f : 1
  apply Lp.ext
  change ∀ᵐ u, A ((energyWindow a b S).action f) u = A f u
  filter_upwards [h ((energyWindow a b S).action f),h f] with u hu hv
  rw [hu,hv,energyAction,energyAction]
  apply integral_congr_ae
  filter_upwards [(energyWindow a b S).ae_action f] with v hv'
  rw [hv']
  by_cases h : v ∈ Icc (S*a) (S*b)
  · simp [energyWindow,h]
  · simp [hz u v h]

theorem Represents.window_output (h : Represents G A)
    (hz : ∀ u v, u ∉ Icc (S*c) (S*d) → G u v = 0) :
    (posOp (energyWindow c d S)).comp A = A := by
  ext f : 1
  apply Lp.ext
  change ∀ᵐ u, (energyWindow c d S).action (A f) u = A f u
  filter_upwards [h f,(energyWindow c d S).ae_action (A f)] with u hu hv
  rw [hv]
  by_cases hx : u ∈ Icc (S*c) (S*d)
  · simp [energyWindow,hx]
  · have he (v : ℝ) := hz u v hx
    simp [hu,energyAction,he]

end Flandrin.OpposingTemporal.Stationary.Low
