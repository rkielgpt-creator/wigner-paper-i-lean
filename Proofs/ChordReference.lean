module
public import ChordPowerSums
public import ChordSeparation

@[expose] public section

/-!
# The disk reference moments in bp:continuation
OUR-ADAPTATION of the planar team's strip.tex at 917b7d15.
-/
open Set Metric
open scoped Topology
noncomputable section
namespace Wigner.Strip.Chord
variable {r R : ℝ} {u v x : ℂ}

def diskY (w : ℂ) : ℂ := (w - w⁻¹) / (2 * Complex.I)

lemma ring_ne_zero (hr : 0 < r) {w : ℂ} (hw : w ∈ ringRegion r R) : w ≠ 0 := by
  rintro rfl
  exact hw.2 (mem_ball_self hr)

lemma disk_factor (huv : u*v = 1) (hs : u+v = 2*x) {w : ℂ} (hw : w ≠ 0) :
    diskX w - x = (w-u)*(w-v)*(2*w)⁻¹ := by
  unfold diskX
  field_simp
  linear_combination -huv + w * hs

theorem disk_moments (hr : 0 < r) (huv : u*v = 1) (hs : u+v = 2*x)
    (hu : r < ‖u‖ ∧ ‖u‖ < R) (hv : r < ‖v‖ ∧ ‖v‖ < R) :
    annulusMoment r R diskX diskY 1 x = 0 ∧
    annulusMoment r R diskX diskY 2 x = 2 * (1 - x ^ 2) := by
  let Q : ℂ → ℂ := fun w => (2*w)⁻¹
  have hY : DifferentiableOn ℂ diskY (ringRegion r R) := by
    intro w hw
    have hw' := ring_ne_zero hr hw
    apply DifferentiableAt.differentiableWithinAt
    unfold diskY
    fun_prop
  have hQ : AnalyticOnNhd ℂ Q (ringRegion r R) := by
    intro w hw
    have hw' := ring_ne_zero hr hw
    exact (analyticAt_const.mul analyticAt_id).inv (by simp [hw'])
  have hn : ∀ w ∈ ringRegion r R, Q w ≠ 0 := by
    intro w hw
    simp [Q, ring_ne_zero hr hw]
  have he (w : ℂ) (hw : w ∈ sphere (0:ℂ) r ∪ sphere 0 R) :
      ∀ᶠ z in 𝓝 w, diskX z - x = (z-u)*(z-v)*Q z := by
    exact (eventually_ne_nhds (ring_ne_zero hr (boundary_ring (hu.1.trans hu.2).le hw))).mono
      fun _ hz => disk_factor huv hs hz
  have h := annulusMoment_of_factor hr hu hv hY hQ hn he
  rw [h 1, h 2, diskY, diskY, inv_eq_of_mul_eq_one_right huv,
    inv_eq_of_mul_eq_one_right ((mul_comm v u).trans huv)]
  constructor
  · simp only [pow_one, ← add_div]; ring
  · rw [div_pow, div_pow, mul_pow, Complex.I_sq]
    have hsq : (u-v)^2 = 4 * (x^2-1) := by
      linear_combination (u+v+2*x)*hs - 4*huv
    rw [show (v-u)^2 = (u-v)^2 from by ring, hsq]
    ring

#print axioms disk_moments
end Wigner.Strip.Chord
