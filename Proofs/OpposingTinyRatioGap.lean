module
public import OpposingTinyRatioGeometry

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingCutoff
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff Interval
open Real
open Flandrin.OpposingByParts
namespace TinyRatio
attribute [local instance] Measure.Subtype.measureSpace


variable {K b c d β q η ρ z g U W θ ε L : ℝ} {s : Params}

theorem gap (hb : 1 ≤ β) (hq : 0 < q) (hη : 0 < η) (hρ : 0 < ρ)
    (hK : 0 ≤ K) (hh : cutoff K b c d * ρ ≤ q) (he : η ≤ K*ρ)
    (hz : z ∈ Icc (1/2:ℝ) 2) (hg : |g| ≤ 2)
    (hc : 0 < c) (hu : U ∈ Icc c d) (hw : W ∈ Icc (0:ℝ) b)
    (hr : 4*β*q^2+8*β*q*η ≤ 1/2) (θ : ℝ) :
    let p := lowNonresPointDot q η ρ z g U W θ
    (1/4:ℝ) ≤ lowNonresRadDot β p ∧ c/120 ≤ |lowNonresNormalizedDerivativeDot β p| := by
  intro p
  obtain ⟨_,hη',hn⟩ := small_scales hK hc hρ he hh
  have hz₀ : 0 ≤ z := by linarith [hz.1]
  have hrad : (1/2:ℝ) ≤ lowNonresRadDot β p ∧ lowNonresRadDot β p ≤ 3/2 :=
    lowNonres_rad_bounds_dot (zero_lt_one.trans_le hb) hq hη.le hz₀ hz.2 hg hr
  let t := lowNonresTDot β p
  have ht : 1 ≤ t := by
    have h : (1/2:ℝ) ≤ √(lowNonresRadDot β p) := le_sqrt_of_sq_le (by linarith [hrad.1])
    change 1 ≤ 2*√(lowNonresRadDot β p)
    linarith
  have ht' : t ≤ 3 := by
    have h : √(lowNonresRadDot β p) ≤ 3/2 := sqrt_le_iff.mpr ⟨by norm_num,by linarith [hrad.2]⟩
    change 2*√(lowNonresRadDot β p) ≤ 3
    linarith
  have hl := leading hb hq hη hη' hz hg ht ht'
  have hx := mul_le_mul hl hu.1 hc.le ((by norm_num : (0:ℝ) ≤ 1/60).trans hl)
  have hw₀ := hw.1
  have he' : |ρ/q*√(U*W)*cos θ| ≤ c/240 := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ ρ/q*√(U*W))]
    exact (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans
      ((mul_le_mul_of_nonneg_left (sqrt_le_sqrt (mul_le_mul hu.2 hw.2 hw₀
        ((hc.le.trans hu.1).trans hu.2))) (div_pos hρ hq).le).trans hn)
  have ht₀ := zero_lt_one.trans_le ht
  have hm : 0 ≤ (1/2+1/t)*ρ^2*W := by positivity
  refine ⟨(by norm_num : (1/4:ℝ) ≤ 1/2).trans hrad.1,le_trans ?_ (le_abs_self _)⟩
  let D := lowNonresScaleDot q η
  have hD : D = q := max_eq_left (by linarith)
  change c/120 ≤ (2*β*((q/D)*z^2+2*z*(η/D)*g)/(t*(t+2)))*U +
    (1/2+1/t)*(q/D)*ρ^2*W+(ρ/D)*√(U*W)*cos θ
  rw [hD,div_self hq.ne',one_mul,mul_one]
  linarith only [hx,hm,(abs_le.mp he').1,hc]

theorem rad (hb : 1 ≤ β) (hε : ε ≤ 1/(40*β)) (hs : Shell ε L s) :
    4*β*s.q^2+8*β*s.q*s.eta ≤ 1/2 := by
  have hβ := zero_lt_one.trans_le hb
  have hδ : ε ≤ 1 := hε.trans ((div_le_one (by positivity)).mpr (by linarith))
  have h : β*s.q ≤ 1/40 := by
    have hh := hs.upper.trans hε
    field_simp at hh ⊢
    linarith only [hh]
  have h₁ := mul_le_mul h (hs.upper.trans hδ) hs.q.le (by norm_num : (0:ℝ) ≤ 1/40)
  have h₂ := mul_le_mul h (hs.small.trans hδ) hs.eta.le (by norm_num : (0:ℝ) ≤ 1/40)
  nlinarith only [h₁,h₂]

#print axioms gap
#print axioms rad

end TinyRatio
end Flandrin.OpposingTemporal.Stationary.Low
