module
public import CompareProfiles
public import WignerSupplementSeparatedAuthorBumpsDot

@[expose] public section

/-! The separated coefficient estimates and the local input estimate
apply to exactly the same physical vector integral. -/
noncomputable section
namespace Flandrin.Graph
open Filter Matrix Metric Set MeasureTheory Wigner.SupplementPV InverseCutoff
open scoped Topology Matrix.Norms.Operator Real
variable {d : ℕ} {P Q : Mat d} {r A B : ℝ}

def localPhysical (P Q : Mat d) (p : ℝ × ℝ) : PhysicalH d →L[ℂ] PhysicalH d :=
  (physicalPair P Q p.1 p.2).toContinuousLinearEquiv.toContinuousLinearMap

theorem localPhysical_cont (hd : 0 < d) (hp : P.IsSymm) (hq : Q.IsSymm) :
    ∃ u : ℝ, 0 < u ∧ ∀ v : PhysicalH d,
      ContinuousOn (fun p => localPhysical P Q p v) (separatedLocalSquareDot u) := by
  obtain ⟨U,hU,he⟩ := physical_extension hd hp hq
  obtain ⟨u,hu,h⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp he
  refine ⟨u,hu,fun v => (hU v).continuousOn.congr ?_⟩
  intro p hp'
  have hb : p ∈ closedBall (0:ℝ × ℝ) u := by
    rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le (abs_le.mpr hp'.1) (abs_le.mpr hp'.2)
  exact congrArg (fun T : Lift d => T v) (h hb).symm

theorem localPhysical_box {ψ χ : ℕ → ℝ → ℂ} {j k : ℕ}
    (hψ : LocalBump (ψ j) A) (hχ : LocalBump (χ k) B)
    (hr : 0 < r) {u : ℝ} (hu : 2*r ≤ u) (a b : ℝ) (v : PhysicalH d)
    (hc : ContinuousOn (fun p => localPhysical P Q p v) (separatedLocalSquareDot u)) :
    separatedScaledBoxDot (fun x y => localPhysical P Q (x,y) v)
      (separatedAuthorBumpDot ψ a r j) (separatedAuthorBumpDot χ b r k)
      (separatedDyadicScaleDot r j) (separatedDyadicScaleDot r k) =
      scaledPiece (physicalPair P Q) v (ψ j) (χ k) a b (scale r j) (scale r k) := by
  let : SFinite separatedBumpMeasureDot := by unfold separatedBumpMeasureDot; infer_instance
  let X := separatedAuthorBumpDot ψ a r j
  let Y := separatedAuthorBumpDot χ b r k
  have hx : ContinuousOn X separatedBumpIntervalDot :=
    (hψ.cont.mul (continuous_iff_continuousAt.mpr fun x =>
      (char_hasDeriv (a*scale r j) x).continuousAt)).continuousOn
  have hy : ContinuousOn Y separatedBumpIntervalDot :=
    (hχ.cont.mul (continuous_iff_continuousAt.mpr fun y =>
      (char_hasDeriv (b*scale r k) y).continuousAt)).continuousOn
  have hs (l : ℕ) : 2 * scale r l ≤ u :=
    (mul_le_mul_of_nonneg_left (scale_le hr.le l) (by norm_num)).trans hu
  have hi := separatedScaledBox_integrable_dot (fun x y => localPhysical P Q (x,y) v)
    X Y (scale_pos hr j).le (scale_pos hr k).le (hs j) (hs k) hx hy hc
  rw [separatedDyadicScale_author_eq_dot,separatedDyadicScale_author_eq_dot,
    separatedScaledBoxDot,separatedWeightedBoxDot,integral_prod_symm _ hi]
  unfold scaledPiece productPiece
  rw [hχ.axis_window,intervalIntegral.integral_of_le (by norm_num),← integral_Icc_eq_integral_Ioc]
  apply integral_congr_ae
  filter_upwards with y
  rw [hψ.axis_window,intervalIntegral.integral_of_le (by norm_num),← integral_Icc_eq_integral_Ioc,
    ← integral_smul]
  apply integral_congr_ae
  filter_upwards with x
  change (X x * Y y) • localPhysical P Q (scale r j*x,scale r k*y) v =
    Y y • X x • localPhysical P Q (scale r j*x,scale r k*y) v
  rw [mul_comm,mul_smul]

#print axioms localPhysical_cont
#print axioms localPhysical_box
end Flandrin.Graph
