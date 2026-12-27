module
public import FixedDirichlet

@[expose] public section
/-! Uniformly bounded approximations to one-sided cuts. -/
noncomputable section
namespace Flandrin.FixedCount.Dirichlet
open MeasureTheory Real Set Filter Topology

theorem small_argument (R : ℝ) : |integral R| ≤ |R| := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=R)
    (f:=sinc) (C:=1) (fun x _ => by rw [Real.norm_eq_abs]; exact abs_sinc_le_one x)
  simpa [integral, Real.norm_eq_abs] using h

theorem integral_neg (R : ℝ) : integral (-R) = - integral R := by
  have h := intervalIntegral.integral_comp_neg sinc (a:=0) (b:=R)
  simp only [sinc_neg,neg_zero] at h
  unfold integral
  rw [intervalIntegral.integral_symm,← h]

theorem uniform (R : ℝ) : |integral R| ≤ π/2 + 2 := by
  have aux (x : ℝ) (hx : 0 ≤ x) : |integral x| ≤ π/2 + 2 := by
    rcases le_total x 1 with h|h
    · exact (small_argument x).trans (by rw [abs_of_nonneg hx]; linarith [pi_pos])
    have he := dirichlet_error (zero_lt_one.trans_le h)
    have he' := (abs_le.mp (he.trans (div_le_self (by norm_num) h)))
    exact abs_le.mpr ⟨by linarith [pi_pos],by linarith⟩
  rcases le_total 0 R with h|h
  · exact aux R h
  · simpa only [integral_neg,abs_neg] using aux (-R) (neg_nonneg.mpr h)

theorem limit_pos : Tendsto integral atTop (𝓝 (π/2)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_gt_atTop (2/ε),eventually_gt_atTop (0:ℝ)] with x hx hx'
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (dirichlet_error hx') ((div_lt_iff₀ hx').mpr ((div_lt_iff₀' hε).mp hx))

theorem limit_zero : Tendsto integral (𝓝 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hε] with x hx
  rw [Real.dist_eq,sub_zero]
  rw [Metric.mem_ball,Real.dist_eq,sub_zero] at hx
  exact (small_argument x).trans_lt hx

def step (ε U s : ℝ) := 1/2 + (integral (U*s)-integral (ε*s))/π

theorem step_bound (ε U s : ℝ) : |step ε U s| ≤ 4 := by
  unfold step
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2),abs_div,abs_of_pos pi_pos]
  have h := abs_sub (integral (U*s)) (integral (ε*s))
  have hh : |integral (U*s) - integral (ε*s)|/π ≤ 3 :=
    (div_le_iff₀ pi_pos).mpr (by linarith [uniform (U*s),uniform (ε*s),two_le_pi])
  linarith

theorem step_tendsto {α : Type*} {l : Filter α} {ε U : α → ℝ}
    (he : Tendsto ε l (𝓝 0)) (hU : Tendsto U l atTop) {s : ℝ} (hs : s ≠ 0) :
    Tendsto (fun x => step (ε x) (U x) s) l (𝓝 (if 0 < s then 1 else 0)) := by
  have hε : Tendsto (fun x => integral (ε x*s)) l (𝓝 0) :=
    limit_zero.comp (by simpa using he.mul_const s)
  rcases lt_or_gt_of_ne hs with h|h
  · have hl : Tendsto (fun x => integral (U x*s)) l (𝓝 (-(π/2))) := by
      have ht := (limit_pos.comp (hU.atTop_mul_const (neg_pos.mpr h))).neg
      simpa only [Function.comp_def,mul_neg,integral_neg,neg_neg] using ht
    simp only [ite_eq_right (not_lt.mpr h.le)]
    convert (tendsto_const_nhds (x:=(1:ℝ)/2)).add ((hl.sub hε).div_const π) using 2
    · rfl
    field_simp [pi_ne_zero]
    ring
  · have hl : Tendsto (fun x => integral (U x*s)) l (𝓝 (π/2)) :=
      limit_pos.comp (hU.atTop_mul_const h)
    simp only [ite_eq_left h]
    convert (tendsto_const_nhds (x:=(1:ℝ)/2)).add ((hl.sub hε).div_const π) using 2
    · rfl
    field_simp [pi_ne_zero]
    ring

#print axioms uniform
#print axioms step_bound
#print axioms step_tendsto
end Flandrin.FixedCount.Dirichlet
