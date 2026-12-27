module
public import OpposingLowAverage

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

open Flandrin.OpposingCutoff
variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem primitive_deriv (t : ℝ) : HasDerivAt primitive (chirp t) t :=
  intervalIntegral.integral_hasDerivAt_right
    (chirp_smooth.continuous.intervalIntegrable _ _)
    (chirp_smooth.continuous.stronglyMeasurableAtFilter _ _) chirp_smooth.continuous.continuousAt

theorem primitive_smooth : ContDiff ℝ ∞ primitive := by
  have he : deriv primitive = chirp := funext fun t => (primitive_deriv t).deriv
  exact contDiff_infty_iff_deriv.mpr ⟨fun t => (primitive_deriv t).differentiableAt,
    by rw [he]; exact chirp_smooth⟩

def normalized (a b m : ℝ) (f : E × ℝ → ℂ) (x : E) :=
  (m:ℂ) * ∫ t in a..b, f (x,t)*chirp (m*t)

def partialT (f : E × ℝ → ℂ) (x : E × ℝ) := fderiv ℝ f x (0,1)

def integratedByParts (m : ℝ) (f : E × ℝ → ℂ) (x : E × ℝ) :=
  partialT f x * primitive (m*x.2)

theorem osc_identity {f : E × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (a b m : ℝ) (x : E) :
    normalized a b m f x =
      f (x,b)*primitive (m*b) - f (x,a)*primitive (m*a) -
        ∫ t in a..b, integratedByParts m f (x,t) := by
  have hu (t : ℝ) : HasDerivAt (fun r => f (x,r)) (partialT f (x,t)) t :=
    (hf.differentiable (by simp) (x,t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))
  have hv (t : ℝ) : HasDerivAt (fun r => primitive (m*r)) (chirp (m*t)*m) t := by
    have he := (primitive_deriv (m*t)).scomp t ((hasDerivAt_id' t).const_mul m)
    simp only [mul_one,Complex.real_smul,Function.comp_def,mul_comm (m:ℂ)] at he
    exact he
  have hs : ContDiff ℝ ∞ (partialT f) :=
    (hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
  have hc : Continuous (fun t => partialT f (x,t)) :=
    hs.continuous.comp (continuous_const.prodMk continuous_id)
  have hd : Continuous (fun t => chirp (m*t)*m) :=
    (chirp_smooth.continuous.comp (continuous_const.mul continuous_id)).mul continuous_const
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t _ => hu t) (fun t _ => hv t)
    (hc.intervalIntegrable a b) (hd.intervalIntegrable a b)
  unfold normalized integratedByParts
  rw [← he,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp
  ring

variable {f : ι → E × ℝ → ℂ} {m : ι → ℝ} {a b : ℝ} {S : Set E}

theorem osc_control (hs : IsCompact S) (m : ι → ℝ)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hc : Control (S ×ˢ [[a,b]]) f) :
    Control S (fun i => normalized a b (m i) (f i)) := by
  have he (t : ℝ) (ht : t ∈ [[a,b]]) : Control S (fun i x => f i (x,t)*primitive (m i*t)) := by
    have hd := (fixed_control hs hc).pre (fun i => (i,(⟨t,ht⟩ : ↥([[a,b]]))))
    exact product hd (Control.const S (u:=fun i => primitive (m i*t))
      (by norm_num : (0:ℝ) ≤ 3) (fun i => primitive_bound _))
  have h₁ : Control (S ×ˢ [[a,b]]) (fun i => partialT (f i)) := hc.dir (0,1)
  have h₂ : ∀ i, ContDiff ℝ ∞ (integratedByParts (m i) (f i)) :=
    fun i => (((hf i).fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const).mul
      (primitive_smooth.comp (contDiff_const.mul contDiff_snd))
  have h₃ := product (fixed_control hs h₁) (Control.const S
    (u:=fun j : ι × ↥([[a,b]]) => primitive (m j.1*j.2)) (by norm_num : (0:ℝ) ≤ 3)
    (fun _ => primitive_bound _))
  have h₄ := average_control (a:=a) (b:=b) h₂ h₃
  have hid (i : ι) : normalized a b (m i) (f i) =
      fun x => f i (x,b)*primitive (m i*b) - f i (x,a)*primitive (m i*a) -
      ∫ t in a..b, integratedByParts (m i) (f i) (x,t) :=
    funext (osc_identity (hf i) a b (m i))
  rw [funext hid]
  exact ((he b right_mem_uIcc).sub (he a left_mem_uIcc)).sub h₄

end Flandrin.OpposingTemporal.Stationary.Low
