module
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Tactic

@[expose] public section

/-!
# Two poles between concentric circles
OUR-ADAPTATION of the bounded planar team's power-sum calculation
in strip.tex at 917b7d15. Repeated roots contribute twice.
-/
open Set Metric
noncomputable section
namespace Wigner.Strip.Chord
variable {r R : ℝ} {u v : ℂ}

def ringRegion (r R : ℝ) := closedBall (0 : ℂ) R \ ball 0 r

private lemma smoothRing {g : ℂ → ℂ} (hr : 0 < r) (hle : r ≤ R)
    (hg : DifferentiableOn ℂ g (ringRegion r R)) :
    (∮ z in C(0,R), g z) = ∮ z in C(0,r), g z := by
  apply Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
    hr hle countable_empty hg.continuousOn
  intro z hz
  exact hg.differentiableAt (Filter.mem_of_superset
    ((isOpen_ball.sdiff isClosed_closedBall).mem_nhds hz.1)
    fun _ h => ⟨ball_subset_closedBall h.1, fun hh => h.2 (ball_subset_closedBall hh)⟩)

private lemma invInner (hr : 0 < r) (hu : r < ‖u‖) :
    (∮ z in C(0,r), (z-u)⁻¹) = 0 := by
  have hf : DifferentiableOn ℂ (fun z => (z-u)⁻¹) (closedBall (0:ℂ) r) := by
    apply (differentiableOn_id.sub_const u).inv
    intro z hz
    exact sub_ne_zero.mpr (by rintro rfl; exact hu.not_ge (by simpa using hz))
  exact DiffContOnCl.circleIntegral_eq_zero hr.le (hf.diffContOnCl_ball (Subset.refl _))

private lemma ring_split (t : ℝ) (ht : 0 ≤ t) (hsub : sphere (0:ℂ) t ⊆ ringRegion r R)
    (hu : ‖u‖ ≠ t) (hv : ‖v‖ ≠ t) (f g : ℂ → ℂ)
    (hg : DifferentiableOn ℂ g (ringRegion r R)) (p q : ℂ)
    (h : ∀ z ∈ sphere (0:ℂ) t, f z = g z + p * (z-u)⁻¹ + q * (z-v)⁻¹) :
    (∮ z in C(0,t), f z) = (∮ z in C(0,t), g z) +
      p * (∮ z in C(0,t), (z-u)⁻¹) + q * (∮ z in C(0,t), (z-v)⁻¹) := by
  have hi (w a : ℂ) (hw : ‖w‖ ≠ t) : CircleIntegrable (fun z => a * (z-w)⁻¹) 0 t := by
    refine ContinuousOn.circleIntegrable ht (continuousOn_const.mul ?_)
    apply (continuousOn_id.sub continuousOn_const).inv₀
    intro z hz
    exact sub_ne_zero.mpr (by rintro rfl; exact hw (by simpa [mem_sphere] using hz))
  have hgi := (hg.continuousOn.mono hsub).circleIntegrable ht
  have hij : CircleIntegrable (fun z => g z + p * (z-u)⁻¹) 0 t := hgi.add (hi u p hu)
  rw [circleIntegral.integral_congr (g := fun z => g z + p * (z-u)⁻¹ + q * (z-v)⁻¹)
    ht (fun z hz => h z hz), circleIntegral.integral_add hij (hi v q hv),
    circleIntegral.integral_add hgi (hi u p hu), circleIntegral.integral_const_mul,
    circleIntegral.integral_const_mul]

theorem two_pole_sum (hr : 0 < r) (hu : r < ‖u‖ ∧ ‖u‖ < R)
    (hv : r < ‖v‖ ∧ ‖v‖ < R) (f g : ℂ → ℂ)
    (hg : DifferentiableOn ℂ g (ringRegion r R)) (p q : ℂ)
    (h : ∀ z ∈ sphere (0:ℂ) r ∪ sphere 0 R, f z = g z + p * (z-u)⁻¹ + q * (z-v)⁻¹) :
    (2 * Real.pi * Complex.I : ℂ)⁻¹ •
      (circleIntegral f 0 R - circleIntegral f 0 r) = p + q := by
  have hle := (hu.1.trans hu.2).le
  have hsub (t : ℝ) (ht : r ≤ t) (ht' : t ≤ R) : sphere (0:ℂ) t ⊆ ringRegion r R := by
    intro z hz
    rw [mem_sphere] at hz
    exact ⟨mem_closedBall.mpr (hz.le.trans ht'), fun h' =>
      (ht.trans hz.ge).not_gt (mem_ball.mp h')⟩
  rw [ring_split R (hr.le.trans hle) (hsub R hle le_rfl) hu.2.ne hv.2.ne f g hg p q
        (fun z hz => h z (.inr hz)),
      ring_split r hr.le (hsub r le_rfl hle) hu.1.ne' hv.1.ne' f g hg p q
        (fun z hz => h z (.inl hz)),
      smoothRing hr hle hg, invInner hr hu.1, invInner hr hv.1,
      circleIntegral.integral_sub_inv_of_mem_ball (show u ∈ ball (0:ℂ) R by simpa using hu.2),
      circleIntegral.integral_sub_inv_of_mem_ball (show v ∈ ball (0:ℂ) R by simpa using hv.2),
      smul_eq_mul]
  have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  rw [← div_eq_inv_mul, div_eq_iff hne]
  ring

#print axioms two_pole_sum
end Wigner.Strip.Chord
