module
public import LocalBandPiece
public import WignerSupplementMixedAxisRemainderDot
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-! Comparison along a one-parameter subgroup. A unit vector in a
physical input band has graph norm at most twice the lower endpoint.
The mixed third-derivative estimate is used only on the finite
dimensional parameter side. -/

noncomputable section
namespace Flandrin.Graph
open Wigner.SupplementPV FixedCount.Oscillator Set

variable {d : ℕ} {N r C L : ℝ} {v : PhysicalH d}

theorem Band.graph_bound (hd : 0 < d) (hN : 0 < N) (hv : ‖v‖ ≤ 1) (hb : Band N v) :
    ∃ x, embed hd x = v ∧ ‖x‖ ≤ 2*N := by
  let b := fun k : Fin d → ℕ => min (oscillatorWeightDot d k) (2*N)
  have h : Diagonal b (2*N) := by
    refine ⟨by positivity,fun k => ⟨le_min ?_ (by positivity),min_le_right _ _⟩⟩
    exact zero_le_one.trans (oscillatorWeight_ge_one_dot d hd k)
  let w := (synth d).symm v
  refine ⟨h.operator w,?_,(h.linear_bound w).trans
    (mul_le_of_le_one_right (by positivity) ((synth_symm_norm v).le.trans hv))⟩
  rw [embed_apply]
  apply (synth d).symm.injective
  rw [ContinuousLinearEquiv.symm_apply_apply]
  ext k
  change (oscillatorWeightDot d k:ℂ)⁻¹ * (h.operator w k) = w k
  rw [h.apply]
  by_cases hz : w k = 0
  · rw [hz,mul_zero,mul_zero]
  have bound : oscillatorWeightDot d k ≤ 2*N := (hb k hz).2.le
  have hne : (oscillatorWeightDot d k : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le (oscillatorWeight_ge_one_dot d hd k)).ne'
  rw [show b k = oscillatorWeightDot d k from min_eq_left bound,inv_mul_cancel_left₀ hne]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

structure MixedLog (F : ℝ → ℝ → E) (r C : ℝ) where
  Dx : ℝ → ℝ → E
  M : ℝ → ℝ → E
  Mx : ℝ → ℝ → E
  My : ℝ → ℝ → E
  nonneg : 0 ≤ C
  axisX : ∀ t, F t 0 = 0
  axisY : ∀ t, F 0 t = 0
  zero : M 0 0 = 0
  dx : ∀ x y, |x| ≤ r → |y| ≤ r → HasDerivAt (fun t => F t y) (Dx x y) x
  dm : ∀ x y, |x| ≤ r → |y| ≤ r → HasDerivAt (fun t => Dx x t) (M x y) y
  dmx : ∀ x y, |x| ≤ r → |y| ≤ r → HasDerivAt (fun t => M t y) (Mx x y) x
  dmy : ∀ x y, |x| ≤ r → |y| ≤ r → HasDerivAt (fun t => M x t) (My x y) y
  cx : ∀ y, |y| ≤ r → ContinuousOn (fun t => Dx t y) (Icc (-r) r)
  cm : ∀ x, |x| ≤ r → ContinuousOn (fun t => M x t) (Icc (-r) r)
  cmx : ∀ y, |y| ≤ r → ContinuousOn (fun t => Mx t y) (Icc (-r) r)
  cmy : ∀ x, |x| ≤ r → ContinuousOn (fun t => My x t) (Icc (-r) r)
  bx : ∀ x y, |x| ≤ r → |y| ≤ r → ‖Mx x y‖ ≤ C
  by' : ∀ x y, |x| ≤ r → |y| ≤ r → ‖My x y‖ ≤ C

variable {F : ℝ → ℝ → E}

theorem MixedLog.bound (h : MixedLog F r C) (x y : ℝ) (hx : |x| ≤ r) (hy : |y| ≤ r) :
    ‖F x y‖ ≤ C*|x| *|y| *(|x|+|y|) :=
  mixed_axis_remainder_bound_dot r C h.nonneg F h.Dx h.M h.axisX h.axisY h.dx h.dm h.cx h.cm
    (mixed_derivative_linear_bound_dot r C h.M h.Mx h.My h.zero h.dmx h.dmy h.cmx h.cmy
      h.bx h.by') x y hx hy

/-- The generator acts on the fixed domain vector before the unitary
path, so its graph bound incurs no energy loss along the path. -/
theorem MixedLog.band_difference (h : MixedLog F r C)
    (hd : 0 < d) (hN : 0 < N) (hv : ‖v‖ ≤ 1) (hb : Band N v)
    (A : E → FockH d →L[ℝ] PhysicalH d) (hL : 0 ≤ L) (hA : ∀ X, ‖A X‖ ≤ L*‖X‖)
    (U V : LocalFamily d)
    (hpath : ∀ x y : ℝ, |x| ≤ r → |y| ≤ r →
      ∃ W : ℝ → PhysicalH d ≃ₗᵢ[ℂ] PhysicalH d,
        W 0 = V x y ∧ W 1 = U x y ∧
        ∀ t ∈ Icc (0:ℝ) 1, ∀ z, HasDerivAt (fun s => W s (embed hd z))
          (W t (A (F x y) z)) t)
    (x y : ℝ) (hx : |x| ≤ r) (hy : |y| ≤ r) :
    ‖U x y v - V x y v‖ ≤ (2*L*C)*N*|x| *|y| *(|x|+|y|) := by
  obtain ⟨z,hz,hzN⟩ := hb.graph_bound hd hN hv
  obtain ⟨W,hW₀,hW₁,hW⟩ := hpath x y hx hy
  have he : ‖W 1 (embed hd z) - W 0 (embed hd z)‖ ≤ ‖A (F x y) z‖ :=
    norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun t ht => (hW t ht z).hasDerivWithinAt)
      (fun t _ => (LinearIsometryEquiv.norm_map (W t) _).le)
  rw [hW₀,hW₁,hz] at he
  exact (he.trans ((A (F x y)).le_opNorm z)).trans
    ((mul_le_mul ((hA _).trans (mul_le_mul_of_nonneg_left (h.bound x y hx hy) hL))
      hzN (norm_nonneg _) (by have := h.nonneg; positivity)).trans_eq (by ring))

#print axioms Band.graph_bound
#print axioms MixedLog.bound
#print axioms MixedLog.band_difference
end Flandrin.Graph
