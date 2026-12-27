module
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import DividedChord

@[expose] public section

/-! At an analytic oval's endpoint, the two intersections in a Morse coordinate
are at opposite square roots. Cauchy's formula removes this root from their
divided difference, preserving joint holomorphy in the direction and depth. -/

noncomputable section
namespace Wigner.Oval
open Real MeasureTheory Set Filter Metric Topology Wigner.Strip.Interior
open scoped Interval

variable {U : Set ℂ} {r : ℝ} {f : ℂ → ℂ → ℂ} {t v : ℂ}

/-- The averaged odd part, evaluated at the squared coordinate. -/
def oddChord (r : ℝ) (f : ℂ → ℂ → ℂ) (t w : ℂ) : ℂ :=
  (2 * π * Complex.I)⁻¹ * ∮ z in C(0,r), f t z / (z^2 - w)

private lemma sq_sub_ne {w z : ℂ} (hw : w ∈ ball 0 (r^2)) (hz : z ∈ sphere 0 r) :
    z^2 - w ≠ 0 := by
  apply sub_ne_zero.mpr
  apply ne_of_apply_ne norm
  rw [norm_pow, mem_sphere_zero_iff_norm.mp hz]
  exact (mem_ball_zero_iff.mp hw).ne'

theorem oddChord_joint (hr : 0 < r) (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ (Function.uncurry f) (U ×ˢ closedBall 0 r)) :
    AnalyticOnNhd ℂ (Function.uncurry (oddChord r f)) (U ×ˢ ball 0 (r^2)) := by
  let F (q : ℂ × ℂ) (s : ℝ) :=
    (circleMap 0 r s * Complex.I) * (f q.1 (circleMap 0 r s) / (circleMap 0 r s ^ 2 - q.2))
  have hS (s : ℝ) := circleMap_mem_sphere 0 hr.le s
  have hA : AnalyticOnNhd ℂ (fun q => ∫ s in (0:ℝ)..2*π, F q s) (U ×ˢ ball 0 (r^2)) := by
    apply joint_interval hU isOpen_ball (F := F)
    · have hc := hf.continuousOn.comp
        ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_circleMap 0 r).comp continuous_snd)).continuousOn
        (s := (U ×ˢ ball (0:ℂ) (r^2)) ×ˢ [[(0:ℝ),2*π]])
        (fun q hq => ⟨hq.1.1,sphere_subset_closedBall (hS _)⟩)
      exact (((continuous_circleMap 0 r).comp continuous_snd).mul continuous_const).continuousOn.mul
        (hc.div (((continuous_circleMap 0 r).comp continuous_snd |>.pow 2).sub
          (continuous_snd.comp continuous_fst)).continuousOn
          (fun q hq => sq_sub_ne hq.1.2 (hS q.2)))
    · intro s _ p hp
      have h := hf (p.1,circleMap 0 r s) ⟨hp.1,sphere_subset_closedBall (hS s)⟩
      exact analyticAt_const.fun_mul
        ((h.fun_comp (f := fun q : ℂ × ℂ => (q.1, circleMap 0 r s))
          (analyticAt_fst.prod analyticAt_const)).fun_div
          (analyticAt_const.fun_sub analyticAt_snd) (sq_sub_ne hp.2 (hS s)))
  intro p hp
  change AnalyticAt ℂ (fun q : ℂ × ℂ => oddChord r f q.1 q.2) p
  simpa only [oddChord, circleIntegral, deriv_circleMap, smul_eq_mul, F] using
    (analyticAt_const (v := (2 * π * Complex.I)⁻¹)).fun_mul (hA p hp)

private lemma circle_sub_ne {w z : ℂ} (hw : w ∈ ball 0 r) (hz : z ∈ sphere 0 r) : z - w ≠ 0 :=
  sub_ne_zero.mpr (ne_of_apply_ne norm
    ((mem_sphere_zero_iff_norm.mp hz).symm ▸ (mem_ball_zero_iff.mp hw).ne'))

theorem oddChord_mul (hf : AnalyticOnNhd ℂ (f t) (closedBall 0 r))
    (hv : v ∈ ball 0 r) :
    2*v * oddChord r f t (v^2) = f t v - f t (-v) := by
  have hr := pos_of_mem_ball hv
  have hn : -v ∈ ball 0 r := by simpa using hv
  have hi (w : ℂ) (hw : w ∈ ball 0 r) :
      CircleIntegrable (fun z => (z-w)⁻¹ • f t z) 0 r := by
    apply ContinuousOn.circleIntegrable hr.le
    exact ((continuous_id.sub continuous_const).continuousOn.inv₀
      (fun _ hz => circle_sub_ne hw hz)).smul (hf.continuousOn.mono sphere_subset_closedBall)
  have he : (∮ z in C(0,r), 2*v * (f t z / (z^2 - v^2))) =
      (2 * π * Complex.I) * (f t v - f t (-v)) := by
    rw [mul_sub, ← smul_eq_mul (2 * π * Complex.I) (f t v),
      ← smul_eq_mul (2 * π * Complex.I) (f t (-v)),
      ← hf.differentiableOn.circleIntegral_sub_inv_smul hv,
      ← hf.differentiableOn.circleIntegral_sub_inv_smul hn,
      ← circleIntegral.integral_sub (hi _ hv) (hi _ hn)]
    apply circleIntegral.integral_congr hr.le
    intro z hz
    have h₁ := circle_sub_ne hv hz
    have h₂ := circle_sub_ne hn hz
    simp only [smul_eq_mul, sq_sub_sq]
    rw [← sub_neg_eq_add z v]
    field_simp
    ring
  rw [oddChord, mul_left_comm, ← circleIntegral.integral_const_mul, he,
    inv_mul_cancel_left₀ Complex.two_pi_I_ne_zero]

set_option maxHeartbeats 800000 in
/-- Its value at the branch point is the transverse speed. -/
theorem oddChord_zero (hr : 0 < r) (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ (Function.uncurry f) (U ×ˢ closedBall 0 r))
    (ht : t ∈ U) : oddChord r f t 0 = deriv (f t) 0 := by
  have hf' : AnalyticOnNhd ℂ (f t) (closedBall 0 r) :=
    (hf.curry_right (x := t)).mono fun _ hz => ⟨ht,hz⟩
  have ha : AnalyticAt ℂ (oddChord r f t) (0 ^ 2) :=
    (oddChord_joint hr hU hf).curry_right (x := t) _ ⟨ht,by
      rw [zero_pow (by decide : 2 ≠ 0)]
      exact mem_ball_self (by positivity)⟩
  have hd := (hf' _ (mem_closedBall_self hr.le)).differentiableAt.hasDerivAt
  have hd' : HasDerivAt (fun z : ℂ => f t z - f t (-z))
      (deriv (f t) 0 - deriv (f t) 0 * (-1)) 0 := by
    have hn : HasDerivAt (f t) (deriv (f t) 0) (-0) := by simpa using hd
    exact hd.sub (hn.comp 0 (hasDerivAt_id' (0:ℂ)).neg)
  have hq := ((hasDerivAt_id' (0:ℂ)).const_mul 2).mul
    (ha.differentiableAt.hasDerivAt.comp (h := fun x : ℂ => x^2) 0 ((hasDerivAt_id' (0:ℂ)).pow 2))
  have he := hd'.unique (hq.congr_of_eventuallyEq (by
    filter_upwards [ball_mem_nhds (0:ℂ) hr] with w hw
    exact (oddChord_mul hf' hw).symm))
  simp only [Function.comp_apply, Pi.pow_apply, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, mul_one,
    add_zero, mul_neg, sub_neg_eq_add] at he
  linear_combination -he / 2

#print axioms oddChord_zero
#print axioms oddChord_joint
#print axioms oddChord_mul
end Wigner.Oval
