module
public import OpposingOffWindow
public import OpposingLowEnergyChart

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low.Comparable
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell Flandrin.OpposingCutoff
open scoped ContDiff Interval Topology ComplexConjugate InnerProductSpace

variable {β ξ y : ℝ} {s : Params} {i k : ℤ}

def nearLeft (β : ℝ) := 1/(32*π*β)
def nearRight (β : ℝ) := 1 + 6/(π*β)
def gap (β : ℝ) := 1/(32*β)

theorem gap_pos (hb : 0 < β) : 0 < gap β := by unfold gap; positivity

theorem gap_estimate (hb : 1 ≤ β) (hq : s.q = dyadic i)
    (hy : y ∈ Icc (1/(8*β)) (6/β))
    (h : (offBand (nearLeft β) (nearRight β) i k).value ξ ≠ 0) :
    gap β * (1 + |ξ| *s.q) ≤ |y + 2*π*ξ*s.q| := by
  have hp := zero_lt_one.trans_le hb
  have hg : gap β ≤ π/2 := by
    unfold gap
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.two_le_pi]
  have hq' := hq.symm ▸ dyadic_pos i
  have hn : |ξ| *s.q ∉ Icc (nearLeft β) (nearRight β) := by
    rw [hq]
    exact (offBand_mem.mp h).2
  have ha : |2*π*ξ*s.q| = 2*π*(|ξ| *s.q) := by
    rw [abs_mul,abs_mul,abs_of_pos hq',abs_of_pos (by positivity : 0 < 2*π),mul_assoc]
  rcases lt_or_ge (|ξ| *s.q) (nearLeft β) with he|he
  · have h1 : nearLeft β ≤ 1 := by
      unfold nearLeft
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.two_le_pi]
    have h2 : 2*π*(|ξ| *s.q) ≤ 2*gap β :=
      (mul_le_mul_of_nonneg_left he.le (by positivity)).trans_eq
        (by unfold nearLeft gap; field_simp)
    have h3 : 4 * gap β ≤ y := by
      apply le_trans _ hy.1
      unfold gap
      field_simp
      norm_num
    apply le_trans _ (le_abs_self _)
    linarith only [h2,h3,ha,neg_le_abs (2*π*ξ*s.q),
      mul_le_mul_of_nonneg_left (he.le.trans h1) (gap_pos hp).le]
  · have hr := lt_of_not_ge (fun h' => hn ⟨he,h'⟩)
    have h1 : 1 ≤ |ξ| *s.q := (le_add_of_nonneg_right
      (by positivity : 0 ≤ 6/(π*β))).trans hr.le
    have h2 : y ≤ π*(|ξ| *s.q) := by
      apply hy.2.trans
      rw [← div_le_iff₀' Real.pi_pos]
      unfold nearRight at hr
      convert (le_add_of_nonneg_left zero_le_one).trans hr.le using 1
      field_simp
    have h3 := abs_sub_le (y + 2*π*ξ*s.q) 0 y
    rw [add_sub_cancel_left,sub_zero,zero_sub,abs_neg,abs_of_pos
      (show 0 < y from (by positivity : 0 < 1/(8*β)).trans_le hy.1)] at h3
    linarith only [ha,h2,h3,mul_le_mul_of_nonneg_left h1 (gap_pos hp).le,
      mul_le_mul_of_nonneg_right hg (zero_le_one.trans h1)]

theorem input_phase_scale (s : Params) (ξ W : ℝ) :
    2*π*ξ*inputScale s*W = s.M*(2*π*ξ*s.q)*W := by
  unfold inputScale Params.M Params.lambda
  ring

end Flandrin.OpposingTemporal.Stationary.Low.Comparable
