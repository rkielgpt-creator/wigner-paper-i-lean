module
public import OpposingLowRemaining

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

attribute [local instance] Measure.Subtype.measureSpace
attribute [local instance] interval_volume
open Flandrin.OpposingCutoff Flandrin.OpposingByParts
variable {ι : Type} {β a b c d r δ μ A ε η K : ℝ}

variable {L V δ₀ e : ℝ} {s : Params} {χ : ℝ → ℂ} {H : VAmplitude} {p : Physical} {g : ℝ}

variable {J : ι → VAmplitude} {f : ι → Params}

variable {ζ : ℝ → ℂ} {E : Plane → ℂ} {c₀ : ℝ}

theorem sqrt_gap {x y : ℝ} (hy : 1 ≤ y) : |√x-√y| ≤ |x-y| := by
  have hs : 1 ≤ √y := by simpa only [sqrt_one] using sqrt_le_sqrt hy
  have he := Real.sq_sqrt (zero_le_one.trans hy)
  rcases le_total 0 x with hx|hx
  · calc
      _ ≤ |√x-√y| * |√x+√y| :=
        le_mul_of_one_le_right (abs_nonneg _) ((show 1 ≤ √x+√y by
          linarith [sqrt_nonneg x]).trans (le_abs_self _))
      _ = _ := by rw [← abs_mul,mul_comm,← sq_sub_sq,he,Real.sq_sqrt hx]
  · rw [sqrt_eq_zero_of_nonpos hx,zero_sub,abs_neg,abs_of_nonneg (sqrt_nonneg _),
      abs_of_nonpos (show x-y ≤ 0 by linarith)]
    nlinarith

theorem difference_bound (hb : 1 ≤ β) (hq : 0 < s.q) (he : 0 < s.eta) {x : VPoint}
    (hx : x ∈ maskBox a b c d) : |tDifference β s x| ≤ 16*β*(s.q*s.eta) := by
  let z := x.1.2.1
  let Y := 1+β*(s.q*z)^2
  let X := Y + 2*β*s.q*z*(s.eta*x.2)
  have hy : 1 ≤ Y := le_add_of_nonneg_right (by positivity)
  have hn : lowRad β ((withG s x.2).freq,z) = X := by
    change 1+β*s.q^2*z^2+2*β*s.q*z*(s.eta*x.2) = X
    simp only [X,Y,mul_pow,mul_assoc]
  have hz : 0 < z := (by norm_num : (0:ℝ) < 1/2).trans_le hx.1.2.1.1
  have hz' : z ≤ 2 := hx.1.2.1.2
  have hg : |x.2| ≤ 2 := hx.2.2
  change |2*√(lowRad β ((withG s x.2).freq,z))-2*√Y| ≤ _
  rw [hn,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  calc
    _ ≤ 2*|X-Y| := mul_le_mul_of_nonneg_left (sqrt_gap hy) (by norm_num)
    _ = 4*β*(s.q*s.eta)*(z*|x.2|) := by
      rw [show X-Y = (2*β*s.q*z*s.eta)*x.2 by unfold X; ring,abs_mul,
        abs_of_pos (show 0 < 2*β*s.q*z*s.eta by positivity)]
      ring
    _ ≤ 4*β*(s.q*s.eta)*(2*2) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul hz' hg (abs_nonneg _) (by norm_num))
        (by positivity)
    _ = _ := by ring

theorem deleted (hb : 1 ≤ β) (hl : 16*β ≤ L) (hR : 1 ≤ s.R)
    (hq : 0 < s.q) (he : 0 < s.eta) (hsmall : s.q*s.eta ≤ 1/s.R)
    (hone : ∀ t, |t| ≤ 1 → ζ t = 1) (hh : ChartMask a b c d H) (c₀ : ℝ) (E : Plane → ℂ) :
    remainingMask β c₀ L ζ E H s = fun _ => 0 := by
  funext x
  by_cases hz : H x = 0
  · simp only [remainingMask,hz,zero_mul]
  have hx : x ∈ maskBox a b c d := by
    refine ⟨?_,?_⟩
    · by_contra hn
      exact hz (hh.outside hn _)
    · by_contra hn
      exact hz (hh.band _ _ hn)
  have h : 0 < L := lt_of_lt_of_le (by positivity) hl
  have ht : |tDifference β s x/(L*(1/s.R))| ≤ 1 := by
    rw [abs_div,abs_of_pos (show 0 < L*(1/s.R) by positivity),div_le_one (by positivity)]
    exact (difference_bound hb hq he hx).trans
      (mul_le_mul hl hsmall (by positivity) h.le)
  simp only [remainingMask,hone _ ht,sub_self,mul_zero,zero_mul]

end Flandrin.OpposingTemporal.Stationary.Low
