module
public import OpposingCompRowNorm

@[expose] public section

/-! A scalar Fourier estimate controls the operator norm after
localization to a frequency and a position interval. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low.Comparable
open MeasureTheory Real Set FourierTransform Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell Flandrin.OpposingCutoff
open scoped ContDiff Interval Topology ComplexConjugate InnerProductSpace

variable {a b c d C x y : ℝ} {G : ℝ → ℝ → ℂ} {A : Operator ℝ}
variable {P Q : Symbol ℝ}

theorem localized_norm (hab : a ≤ b) (hcd : c ≤ d) (hC : 0 ≤ C)
    (hp : ∀ ξ, P.value ξ ≠ 0 → ξ ∈ Icc a b)
    (hq : ∀ u, Q.value u ≠ 0 → u ∈ Icc c d)
    (hA : Represents G A) (hc : Continuous (Function.uncurry G))
    (hs : ∀ u v, v ∉ Icc x y → G u v = 0)
    (hf : ∀ u ξ, P.value ξ ≠ 0 → ‖rowFourier G u ξ‖ ≤ C) :
    ‖(posOp Q).comp (A.comp (freqOp P))‖ ≤ √(d-c)*(√(b-a)*C) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  rw [mul_assoc]
  apply interval_norm_bound _ hcd (by positivity)
  filter_upwards [hA (freqOp P f),pos_ae Q (A (freqOp P f))] with u hu hw
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,hw,hu,norm_mul]
  by_cases hh : Q.value u = 0
  · rw [hh,norm_zero,zero_mul]
    exact indicator_nonneg (fun _ _ => by positivity) _
  rw [indicator_of_mem (hq u hh)]
  have hu' : Continuous (G u) :=
    hc.comp (show Continuous (fun v : ℝ => (u,v)) by fun_prop)
  have hs' : HasCompactSupport (G u) := HasCompactSupport.intro isCompact_Icc (hs u)
  exact (mul_le_of_le_one_left (norm_nonneg _) (Q.bound u)).trans
    (radial_row_bound hab hC hp hu' hs' (hf u) f)

theorem offBand_interval (a b : ℝ) (i k : ℤ) (ξ : ℝ)
    (h : (offBand a b i k).value ξ ≠ 0) :
    ξ ∈ Icc (-(2/dyadic (i+k))) (2/dyadic (i+k)) :=
  abs_le.mp ((le_div_iff₀ (dyadic_pos _)).mpr (offBand_mem.mp h).1.2.le)

theorem defect_interval (R c d : ℝ) (r : ℤ) (u : ℝ) (h : (defect R c d r).value u ≠ 0) :
    u ∈ Icc (4*R-R*4^r*d) (4*R-R*4^r*c) := by
  have hm : 4*R-u ∈ Icc (R*4^r*c) (R*4^r*d) := by
    by_contra hn
    exact h (by simp [defect,energyWindow,hn])
  constructor <;> linarith [hm.1,hm.2]

theorem offBand_norm {R : ℝ} {i k r : ℤ}
    (hR : 0 < R) (hcd : c ≤ d) (hC : 0 ≤ C)
    (hA : Represents G A) (hc : Continuous (Function.uncurry G))
    (hs : ∀ u v, v ∉ Icc x y → G u v = 0)
    (hf : ∀ u ξ, (offBand a b i k).value ξ ≠ 0 → ‖rowFourier G u ξ‖ ≤ C) :
    ‖(posOp (defect R c d r)).comp (A.comp (freqOp (offBand a b i k)))‖ ≤
      √(R*4^r*(d-c)) * (√(4/dyadic (i+k))*C) := by
  have hx : 0 ≤ 2/dyadic (i+k) := div_nonneg (by norm_num) (dyadic_pos _).le
  have hy := sub_le_sub_left (mul_le_mul_of_nonneg_left hcd
    (show 0 ≤ R*4^r by positivity)) (4*R)
  refine (localized_norm (neg_le_self hx) hy hC (offBand_interval a b i k)
    (defect_interval R c d r) hA hc hs hf).trans_eq ?_
  rw [show (4*R-R*4^r*c)-(4*R-R*4^r*d) = R*4^r*(d-c) by ring,
    show 2/dyadic (i+k) - -(2/dyadic (i+k)) = 4/dyadic (i+k) by ring]

end Flandrin.OpposingTemporal.Stationary.Low.Comparable
