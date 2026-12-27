module
public import ChordResidues
public import ChordContour

@[expose] public section

/-!
# Power sums from a two-root factorization
OUR-ADAPTATION of the bounded planar team's bp:continuation in strip.tex
at 917b7d15. The factorization retains the annular root-count obligation.
-/
open Set Metric
open scoped Topology
noncomputable section
namespace Wigner.Strip.Chord
variable {r R : ℝ} {u v x : ℂ} {X Y Q : ℂ → ℂ}

lemma ring_nhds (hu : r < ‖u‖ ∧ ‖u‖ < R) : ringRegion r R ∈ 𝓝 u := by
  apply Filter.mem_of_superset ((isOpen_ball.sdiff isClosed_closedBall).mem_nhds
    (show u ∈ ball (0:ℂ) R \ closedBall 0 r by simp [hu.2, not_le.mpr hu.1]))
  exact fun _ h => ⟨ball_subset_closedBall h.1, fun hh => h.2 (ball_subset_closedBall hh)⟩

lemma boundary_ring (h : r ≤ R) {w : ℂ} (hw : w ∈ sphere (0:ℂ) r ∪ sphere 0 R) :
    w ∈ ringRegion r R := by
  simp at hw
  simp [ringRegion]
  rcases hw with he|he <;> simp [he, h]

lemma boundary_ne (hu : r < ‖u‖ ∧ ‖u‖ < R) {w : ℂ}
    (hw : w ∈ sphere (0:ℂ) r ∪ sphere 0 R) : w ≠ u := by
  rintro rfl
  simp [hu.1.ne', hu.2.ne] at hw

private lemma logderiv {w : ℂ} (hu : w ≠ u) (hv : w ≠ v)
    (hq : Q w ≠ 0) (hd : DifferentiableAt ℂ Q w)
    (hf : ∀ᶠ z in 𝓝 w, X z - x = (z-u)*(z-v)*Q z) :
    deriv X w / (X w - x) = deriv Q w / Q w + (w-u)⁻¹ + (w-v)⁻¹ := by
  have hx : HasDerivAt X ((1*(w-v)+(w-u)*1)*Q w + (w-u)*(w-v)*deriv Q w) w := by
    apply HasDerivAt.congr_of_eventuallyEq
      (((((hasDerivAt_id' w).sub_const u).mul ((hasDerivAt_id' w).sub_const v)).mul
        hd.hasDerivAt).add_const x)
    exact hf.mono fun _ h => sub_eq_iff_eq_add.mp h
  rw [hx.deriv, hf.self_of_nhds]
  have hu' := sub_ne_zero.mpr hu
  have hv' := sub_ne_zero.mpr hv
  field_simp
  ring

theorem annulusMoment_of_factor (hr : 0 < r) (hu : r < ‖u‖ ∧ ‖u‖ < R)
    (hv : r < ‖v‖ ∧ ‖v‖ < R)
    (hY : DifferentiableOn ℂ Y (ringRegion r R))
    (hQ : AnalyticOnNhd ℂ Q (ringRegion r R)) (hn : ∀ w ∈ ringRegion r R, Q w ≠ 0)
    (hf : ∀ w ∈ sphere (0:ℂ) r ∪ sphere 0 R,
      ∀ᶠ z in 𝓝 w, X z - x = (z-u)*(z-v)*Q z) (j : ℕ) :
    annulusMoment r R X Y j x = Y u ^ j + Y v ^ j := by
  let f := fun z => Y z ^ j
  have hd : DifferentiableOn ℂ f (ringRegion r R) := hY.pow j
  let g := fun w => f w * (deriv Q w / Q w) + dslope f u w + dslope f v w
  have hg : DifferentiableOn ℂ g (ringRegion r R) :=
    ((hd.mul (hQ.deriv.differentiableOn.div hQ.differentiableOn hn)).add
      ((Complex.differentiableOn_dslope (ring_nhds hu)).mpr hd)).add
        ((Complex.differentiableOn_dslope (ring_nhds hv)).mpr hd)
  refine two_pole_sum hr hu hv _ g hg _ _ ?_
  intro w hw
  have h := boundary_ring (hu.1.trans hu.2).le hw
  have wu := boundary_ne hu hw
  have wv := boundary_ne hv hw
  unfold momentIntegrand
  rw [mul_div_assoc, logderiv wu wv (hn w h) (hQ w h).differentiableAt (hf w hw)]
  unfold g
  rw [dslope_of_ne f wu, dslope_of_ne f wv]
  simp only [slope, smul_eq_mul, vsub_eq_sub, f]
  ring

#print axioms annulusMoment_of_factor
end Wigner.Strip.Chord
