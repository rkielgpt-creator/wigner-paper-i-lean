module
public import ChordDivision
public import ChordRemainder

@[expose] public section

/-!
# The annular moments at two prescribed contacts

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team, bounded planar team's
strip.tex at 5c22cd01, lines 91-115. We use two real-slice contacts to
derive the nonvanishing analytic remainder. This differs from counting
all complex fibers by homotopy.
-/
open Set Metric Filter
open scoped Topology
noncomputable section
namespace Wigner.Strip.Chord

variable {r R ε : ℝ} {X Y : ℂ → ℂ} {u v x : ℂ}

theorem contact_moments (hr : 0 < r) (hr' : r < 1) (hR : 1 < R)
    (hX : AnalyticOnNhd ℂ X (ringRegion r R))
    (hY : AnalyticOnNhd ℂ Y (ringRegion r R))
    (he : ∀ w ∈ rims r R, ‖X w - diskX w‖ ≤ ε)
    (hs : remainderConst r R * (2 * R * ε) < 1)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hxu : X u = x) (hxv : X v = x)
    (hd : u = v → deriv X u = 0) (j : ℕ) :
    annulusMoment r R X Y j x = Y u ^ j + Y v ^ j := by
  have hn {w : ℂ} (hw : w ∈ ringRegion r R) : w ≠ 0 :=
    norm_pos_iff.mp (hr.trans_le (by simpa [ringRegion] using hw.2))
  have hu' : r < ‖u‖ ∧ ‖u‖ < R := by rw [hu]; exact ⟨hr',hR⟩
  have hv' : r < ‖v‖ ∧ ‖v‖ < R := by rw [hv]; exact ⟨hr',hR⟩
  have hE : AnalyticOnNhd ℂ (projError X) (ringRegion r R) := by
    intro w hw
    exact ((analyticAt_const.fun_mul analyticAt_id).fun_mul (hX w hw)).fun_sub
      ((analyticAt_id.fun_pow 2).fun_add analyticAt_const)
  have hb (w : ℂ) (hw : w ∈ rims r R) : ‖projError X w‖ ≤ 2 * R * ε := by
    have hw' := boundary_ring (hr'.trans hR).le hw
    rw [projError_eq (hn hw'),norm_mul,norm_mul,Complex.norm_two]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hw'.1)
      (by norm_num)) (he w hw) (norm_nonneg _) (by linarith)
  obtain ⟨ha,hb'⟩ := annular_remainder hr' hR hu hv hE hb
  let D := dslope (dslope (projError X) u) v
  let Q := fun w : ℂ => (1 + D w) / (2 * w)
  have hne {w : ℂ} (hw : w ∈ ringRegion r R) : 2 * w ≠ 0 :=
    mul_ne_zero two_ne_zero (hn hw)
  refine annulusMoment_of_factor (Q := Q) hr hu' hv' hY.differentiableOn ?_ ?_ ?_ j
  · exact fun w hw => (analyticAt_const.fun_add (ha w hw)).fun_div
      (analyticAt_const.fun_mul analyticAt_id) (hne hw)
  · intro w hw
    apply div_ne_zero _ (hne hw)
    intro hz
    have h : D w = -1 := by linear_combination hz
    have hlt : ‖D w‖ < 1 := (hb' w hw).trans_lt hs
    simp [h] at hlt
  · intro w hw
    filter_upwards [eventually_ne_nhds (hn (boundary_ring (hr'.trans hR).le hw))] with z hz
    unfold Q D
    rw [← mul_div_assoc, eq_div_iff (mul_ne_zero two_ne_zero hz), mul_comm]
    exact contact_division (hX u (mem_of_mem_nhds (ring_nhds hu'))).differentiableAt hxu hxv hd z

#print axioms contact_moments
end Wigner.Strip.Chord
