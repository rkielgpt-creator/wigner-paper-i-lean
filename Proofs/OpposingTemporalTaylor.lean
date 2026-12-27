module
public import OpposingTemporalTransport

@[expose] public section

/-!
Quadratic vanishing from ordinary derivative bounds on a convex
enlargement. Integrating along a segment twice is sufficient. The ambient
product norm is the maximum of the two coordinate norms.
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set

variable {S T : Set Plane} {G C p : ℝ} {y z : Plane} {n : ℕ} {f : Scalar}

theorem Jet.increase (hf : Jet S p n G f) (hp : 0 ≤ p) (hst : T ⊆ S) (h : G ≤ C) :
    Jet T p n C f := by
  induction n generalizing G C f with
  | zero => exact zero_iff.mpr ⟨hf.cont,fun z hz => ((zero_iff.mp hf).2 _ (hst hz)).trans h⟩
  | succ n ih =>
    exact succ_iff.mpr ⟨ih hf.restrict h,hf.diff,
      fun i => ih (hf.derivative i) (mul_le_mul_of_nonneg_right h hp)⟩

theorem Jet.point (hf : Jet S p n G f) (hz : z ∈ S) : ‖f z‖ ≤ G := by
  induction n with
  | zero => exact (zero_iff.mp hf).2 _ hz
  | succ _ ih => exact ih hf.restrict

theorem partial_bound (hf : ∀ i, ‖dir i f z‖ ≤ G) (v : Plane) :
    ‖fderiv ℝ f z v‖ ≤ 2*G*‖v‖ := by
  have he : v = v.1 • axis true + v.2 • axis false := by ext <;> simp [axis]
  have h := congrArg (fderiv ℝ f z) he
  rw [map_add,map_smul,map_smul] at h
  rw [h]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul]
  have hg := (norm_nonneg _).trans (hf true)
  exact (add_le_add (mul_le_mul (norm_fst_le v) (hf true) (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul (norm_snd_le v) (hf false) (norm_nonneg _) (norm_nonneg _))).trans
      (le_of_eq (by ring))

theorem segment_estimate (hf : Differentiable ℝ f)
    (hp : ∀ t ∈ Icc (0:ℝ) 1, ∀ i, ‖dir i f (y+t • (z-y))‖ ≤ G) :
    ‖f z-f y‖ ≤ 2*G*‖z-y‖ := by
  let F (t : ℝ) := f (y+t • (z-y))
  let U (t : ℝ) := fderiv ℝ f (y+t • (z-y)) (z-y)
  have hd (t : ℝ) : HasDerivAt F (U t) t := by
    have hv := ((hasDerivAt_id' t).smul_const (z-y)).const_add y
    rw [one_smul] at hv
    exact (hf _).hasFDerivAt.comp_hasDerivAt t hv
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (f:=F) (f':=U)
    (fun t _ => (hd t).hasDerivWithinAt)
    (fun t ht => partial_bound (hp t (Ico_subset_Icc_self ht)) (z-y))
    1 (right_mem_Icc.mpr zero_le_one)
  simpa [F] using h

theorem segment_mem (hs : Convex ℝ S) (hy : y ∈ S) (hz : z ∈ S)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : y+t • (z-y) ∈ S := by
  rw [show y+t • (z-y) = (1-t) • y + t • z by
    rw [smul_sub,sub_smul,one_smul]; abel]
  exact hs hy hz (sub_nonneg.mpr ht.2) ht.1 (by ring)

theorem quadratic_of_vanishing (hs : Convex ℝ S) (hy : y ∈ S) (hG : 0 ≤ G)
    (hf : Jet S 1 (n+2) G f) (h₀ : f y = 0) (h₁ : ∀ i, dir i f y = 0) :
    quadratic S y (4*G) f := by
  have hd (i : Bool) (z : Plane) (hz : z ∈ S) : ‖dir i f z‖ ≤ 2*G*‖z-y‖ := by
    have hp (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (j : Bool) :
        ‖dir j (dir i f) (y+t • (z-y))‖ ≤ G := by
      simpa only [mul_one] using (((hf.derivative i).derivative j).point (segment_mem hs hy hz t ht))
    simpa [h₁] using segment_estimate (hf.derivative i).diff hp
  constructor
  · intro z hz
    have hp (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (i : Bool) :
        ‖dir i f (y+t • (z-y))‖ ≤ 2*G*‖z-y‖ := by
      refine (hd i _ (segment_mem hs hy hz t ht)).trans ?_
      rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) ht.2) (by positivity)
    have h := segment_estimate hf.diff hp
    rw [h₀,sub_zero] at h
    exact h.trans (le_of_eq (by ring))
  · intro i z hz
    exact (hd i z hz).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

end Flandrin.OpposingTemporal.Stationary
