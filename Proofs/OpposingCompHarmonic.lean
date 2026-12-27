module
public import OpposingCompIntegrand

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low.Comparable
open MeasureTheory Real Set Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell Flandrin.OpposingCutoff
open scoped ContDiff Interval Topology ComplexConjugate InnerProductSpace

attribute [local instance] Measure.Subtype.measureSpace interval_volume

theorem pass_interval {a b n κ : ℝ} (hle : a ≤ b) {F A B : ℝ → ℝ → ℂ}
    (hF : Continuous (Function.uncurry F)) (hA : Continuous (Function.uncurry A))
    (hB : Continuous (Function.uncurry B)) (c : ℂ)
    (hd : ∀ x, Mode n κ (fun y => F y x) (fun y => A y x) (fun y => B y x)) :
    Mode n κ (fun y => c * ∫ x in a..b, F y x) (fun y => c * ∫ x in a..b, A y x)
      (fun y => c * ∫ x in a..b, B y x) := by
  have h (G : ℝ → ℝ → ℂ) (hg : Continuous (Function.uncurry G)) :
      Continuous (Function.uncurry (fun y (x : Icc a b) => G y x)) :=
    hg.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  have hi := pass (h F hF) (h A hA) (h B hB) (integrable_const c) (fun x => hd x)
  have he (f : ℝ → ℂ) : (∫ x : Icc a b, f x*c) = c * ∫ x in a..b, f x := by
    rw [integral_mul_const,mul_comm,integral_subtype measurableSet_Icc,
      integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le hle]
  simpa only [he] using hi

def averaged (F : ℝ → ℝ → ℝ → ℂ) (θ z : ℝ) := ∫ g in (-2:ℝ)..2, F θ z g

theorem pass_box {n κ : ℝ} {F A B : ℝ → ℝ → ℝ → ℂ} (hF : jointly F) (hA : jointly A)
    (hB : jointly B) (c : ℂ)
    (hd : ∀ x z, Mode n κ (fun y => F y x z) (fun y => A y x z) (fun y => B y x z)) :
    Mode n κ (fun θ => c * ∫ x in (1/2:ℝ)..2, averaged F θ x)
      (fun θ => c * ∫ x in (1/2:ℝ)..2, averaged A θ x)
      (fun θ => c * ∫ x in (1/2:ℝ)..2, averaged B θ x) := by
  have hc (G : ℝ → ℝ → ℝ → ℂ) (hg : jointly G) : Continuous (Function.uncurry (averaged G)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f:=fun p : Plane => G p.1 p.2)
      (hg.comp (show Continuous (fun y : Plane × ℝ => (y.1.1,y.1.2,y.2)) by fun_prop))
      continuous_const
  refine pass_interval (by norm_num) (hc F hF) (hc A hA) (hc B hB) c ?_
  intro x
  have hi (G : ℝ → ℝ → ℝ → ℂ) (hg : jointly G) :
      Continuous (Function.uncurry (fun θ => G θ x)) :=
    hg.comp (show Continuous (fun y : Plane => (y.1,x,y.2)) by fun_prop)
  simpa only [one_mul,averaged] using pass_interval (by norm_num : (-2:ℝ) ≤ 2)
    (hi F hF) (hi A hA) (hi B hB) 1 (hd x)

variable {e a b c d r δ μ ε L : ℝ} {s : Params} {H : VAmplitude} {χ : ℝ → ℂ}

theorem harmonic_mode (hp : Panel a b c d r) (hb : Band (shearB e) δ μ) (hd : 2*ε ≤ δ)
    (hε : ε ≤ 1/(8*shearB e)) (hs : Shell ε L s) (hh : ChartMask a b c d H)
    (hm : ∀ k, ChartMask a b c d (changed k s H)) (j n : ℕ) (hχ : ContDiff ℝ ∞ χ)
    (U W : ℝ) :
    Mode n s.kappa (fun θ => harmonicFamily e j χ H n s θ U W)
      (fun θ => harmonicFamily e j χ (changed true s H) n s θ U W)
      (fun θ => harmonicFamily e j χ (changed false s H) n s θ U W) := by
  have hi (G : VAmplitude) (hg : ChartMask a b c d G) :
      jointly (fun θ z g => atPhysicalG e j χ G n (withAngle s θ) (W,z,U) g) :=
    (physical_cont hp hb hd hε hs hg j n hχ).comp
      (show Continuous (fun y : Physical => (y.1,(W,y.2.1,U),y.2.2)) by fun_prop)
  exact pass_box (hi H hh) (hi _ (hm true)) (hi _ (hm false)) ((s.lambda*s.rho:ℝ):ℂ)
    (fun z g => physical_mode hp hb hd hε hs hh j n χ (W,z,U) g)

end Flandrin.OpposingTemporal.Stationary.Low.Comparable

