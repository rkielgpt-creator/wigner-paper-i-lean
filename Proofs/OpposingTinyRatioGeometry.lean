module
public import OpposingLowRadialLift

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


variable {K b c d β q η ρ z g U W : ℝ}

def cutoff (K b c d : ℝ) := 1+64*K+240*√(d*b)/c

theorem cutoff_one (hK : 0 ≤ K) (hc : 0 < c) (b d : ℝ) : 1 ≤ cutoff K b c d := by
  unfold cutoff
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem small_scales (hK : 0 ≤ K) (hc : 0 < c) (hr : 0 < ρ)
    (hη : η ≤ K*ρ) (hh : cutoff K b c d * ρ ≤ q) :
    ρ ≤ q ∧ η ≤ q/64 ∧ ρ/q*√(d*b) ≤ c/240 := by
  have h₁ := cutoff_one hK hc b d
  have h₂ : ρ ≤ q := (le_mul_of_one_le_left hr.le h₁).trans hh
  have hq := hr.trans_le h₂
  have h₃ : 64*K ≤ cutoff K b c d := by
    unfold cutoff
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_left zero_le_one) (by positivity)
  have h₄ : 240*√(d*b)/c ≤ cutoff K b c d :=
    le_add_of_nonneg_left (by positivity)
  refine ⟨h₂,?_,?_⟩
  · linarith only [hη,(mul_le_mul_of_nonneg_right h₃ hr.le).trans hh]
  · have hh' := (mul_le_mul_of_nonneg_right h₄ hr.le).trans hh
    field_simp at hh' ⊢
    linarith only [hh']

theorem leading (hb : 1 ≤ β) (hq : 0 < q) (hη : 0 < η) (hη' : η ≤ q/64)
    (hz : z ∈ Icc (1/2:ℝ) 2) (hg : |g| ≤ 2)
    {t : ℝ} (ht : 1 ≤ t) (ht' : t ≤ 3) :
    1/60 ≤ 2*β*(z^2+2*z*(η/q)*g)/(t*(t+2)) := by
  have hz₀ : 0 ≤ z := by linarith [hz.1]
  have ht₀ := zero_lt_one.trans_le ht
  have hr : |η/q*g| ≤ 1/32 := by
    rw [abs_mul,abs_of_pos (div_pos hη hq)]
    have he : η/q ≤ 1/64 := (div_le_iff₀ hq).mpr (by linarith)
    exact (mul_le_mul he hg (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hm : 1/8 ≤ z^2 + 2*z*(η/q)*g := by
    have hp := mul_le_mul_of_nonneg_left (abs_le.mp hr).1 hz₀
    nlinarith only [hz.1,hz.2,hp,sq_nonneg (z-1/2)]
  have hx : t*(t+2) ≤ 15 := by nlinarith only [ht',
      mul_le_mul_of_nonneg_right ht' ht₀.le]
  apply (le_div_iff₀ (by positivity : 0 < t*(t+2))).mpr
  nlinarith only [hx,mul_le_mul hb hm (by norm_num : (0:ℝ) ≤ 1/8) (zero_le_one.trans hb)]

#print axioms cutoff_one
#print axioms small_scales
#print axioms leading

end TinyRatio
end Flandrin.OpposingTemporal.Stationary.Low
