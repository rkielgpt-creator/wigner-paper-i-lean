module
public import OpposingExtTemporal
public import OpposingLowActualPullback

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube.Ext
open Real Set MeasureTheory Flandrin.OpposingCutoff.Small Flandrin.OpposingShell
open Flandrin.OpposingTemporal.Stationary.Low (shear_pos actualShell actualFactors actualZ actualBump actualShell_eq)
open scoped Real ContDiff

def chart (b q : ℝ) (p : ℝ × ℝ) := (q*p.1,center b (q*p.1)+q*p.2)

theorem chart_integral {b q : ℝ} (hb : 1 ≤ b) (hq : 0 < q) (F : ℝ × ℝ → ℂ) :
    ‖∫ p, F p‖ = q^2*‖∫ p, F (chart b q p)‖ := by
  have hc := (Wide.center_smooth hb).continuous.measurable.comp
    (measurable_fst : Measurable (Prod.fst : ℝ × ℝ → ℝ))
  let H : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
    { toFun := fun p => (p.1,center b p.1+p.2)
      invFun := fun p => (p.1,p.2-center b p.1)
      left_inv := by intro p; simp
      right_inv := by intro p; simp
      measurable_toFun := measurable_fst.prodMk (hc.add measurable_snd)
      measurable_invFun := measurable_fst.prodMk (measurable_snd.sub hc) }
  have hp : MeasurePreserving H volume volume := by
    rw [Measure.volume_eq_prod]
    exact MeasurePreserving.skew_product (g:=fun x y => center b x+y)
      (MeasurePreserving.id volume) (hc.add measurable_snd)
      (Filter.Eventually.of_forall fun x => map_add_left_eq_self volume (center b x))
  have he := Wide.integral_rescale hq hq (fun p => F (H p))
  change (∫ p, F (chart b q p)) = q⁻¹ • q⁻¹ • (∫ p, F (H p)) at he
  rw [he,hp.integral_comp H.measurableEmbedding F,norm_smul,norm_smul,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hq)]
  field_simp

structure Scale (e L l c M q : ℝ) : Prop where
  height : 1 ≤ L
  small : 0 < c
  cap : c ≤ 1/24
  upper : 4*shearB e*l ≤ c
  large : 1 ≤ M
  time : 0 < q
  within : q ≤ 4*l

def mask (e L l c M q : ℝ) :=
  actualShell e M (1/2) l L c (fun τ => retainedCut (τ/l)) q

def pulled (e L l c M q : ℝ) (j : ℕ) (χ : ℝ → ℝ) (X Y : Four) (p : ℝ × ℝ) :=
  exteriorKernel e M q j χ (mask e L l c M q) X Y (chart (shearB e) q p)

variable {e L l c M q z u : ℝ}

theorem Scale.tight (s : Scale e L l c M q) : shearB e*q ≤ c := by
  have h := mul_le_mul_of_nonneg_left s.within (zero_le_one.trans (shear_pos e))
  linarith only [h,s.upper]

theorem Scale.q_small (s : Scale e L l c M q) : q ≤ 1/24 :=
  (le_mul_of_one_le_left s.time.le (shear_pos e)).trans (s.tight.trans s.cap)

theorem Scale.setup (s : Scale e L l c M q) (ha : (M*q)⁻¹ ≤ 4*c) :
    Wide.Setup e L c M q 1 := by
  have hM := zero_lt_one.trans_le s.large
  have hq := s.time
  have hc := s.small
  have h : (M*q)⁻¹ ≤ 1/4 := ha.trans (by linarith only [s.cap])
  rw [← one_div,div_le_div_iff₀ (by positivity) (by positivity)] at h
  exact ⟨s.height,hc,s.cap,s.large,hq,s.tight,by linarith only [s.cap],by linarith only [h]⟩

#print axioms chart_integral
#print axioms Scale.tight
#print axioms Scale.q_small
#print axioms Scale.setup
end Wigner.Opposing.Tube.Ext
