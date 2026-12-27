module
public import OpposingTemporalParametric

@[expose] public section

/-!
A derivative of the phase with respect to the energy parameter, after
centering and subtracting the critical value, vanishes to second order.
The large factor L multiplying such a derivative is absorbed by the two
powers of the distance to the center. The lemma applies to either of the
first two parameter derivatives.
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set

def quadratic (S : Set Plane) (y : Plane) (D : ℝ) (Q : Scalar) :=
  (∀ z ∈ S, ‖Q z‖ ≤ D*‖z-y‖^2) ∧
    (∀ i, ∀ z ∈ S, ‖dir i Q z‖ ≤ D*‖z-y‖)

variable {S : Set Plane} {K D r L : ℝ} {y : Plane} {n : ℕ}
    {Q : Scalar} {W : Plane → ℝ}

theorem affine_distance (hr : 0 < r) (y z : Plane) :
    r*‖affine r y z-y‖ = ‖z‖ := by
  rw [affine,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    mul_inv_cancel_left₀ hr.ne']

theorem linear_sym (hK : 1 ≤ K) (hr : 1 ≤ r) (hD : 0 ≤ D)
    (hw : ∀ z ∈ affine r y ⁻¹' S, 1 ≤ W z)
    (hg : ∀ z ∈ affine r y ⁻¹' S, 1 + ‖z‖ ≤ K*W z)
    (hQ : Jet S 1 n D Q) (hv : ∀ z ∈ S, ‖Q z‖ ≤ D*‖z-y‖) :
    Sym (affine r y ⁻¹' S) W 1 (D*K) n (dilate r y r Q) := by
  have hr' := lt_of_lt_of_le zero_lt_one hr
  induction n with
  | zero =>
    refine Sym.zero_iff.mpr ⟨continuous_const.mul (hQ.cont.comp (affine_continuous r y)),
      fun z hz => ?_⟩
    rw [dilate,norm_mul,Complex.norm_of_nonneg hr'.le,zpow_one]
    refine (mul_le_mul_of_nonneg_left (hv _ hz) hr'.le).trans ?_
    rw [mul_left_comm,affine_distance hr',mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_left zero_le_one).trans (hg z hz)) hD
  | succ n ih =>
    refine Sym.succ_iff.mpr ⟨ih hQ.restrict,dilate.diff hQ.diff _ _ _,fun i => ?_⟩
    rw [dir_dilate hQ.diff,div_self hr'.ne']
    have h := (hQ.derivative i).scaled (by positivity) zero_le_one hr hr' zero_le_one y hw
    rw [mul_one,one_mul] at h
    exact h.mono hw (by norm_num) hD (le_mul_of_one_le_right hD hK)

theorem quadratic_sym (hK : 1 ≤ K) (hr : 1 ≤ r) (hD : 0 ≤ D)
    (hw : ∀ z ∈ affine r y ⁻¹' S, 1 ≤ W z)
    (hg : ∀ z ∈ affine r y ⁻¹' S, 1 + ‖z‖ ≤ K*W z)
    (hQ : Jet S 1 n D Q) (hv : quadratic S y D Q) :
    Sym (affine r y ⁻¹' S) W 2 (D*K^2) n (dilate r y (r^2) Q) := by
  have hr' := lt_of_lt_of_le zero_lt_one hr
  induction n with
  | zero =>
    refine Sym.zero_iff.mpr ⟨continuous_const.mul (hQ.cont.comp (affine_continuous r y)),
      fun z hz => ?_⟩
    rw [dilate,norm_mul,Complex.norm_of_nonneg (sq_nonneg r),zpow_ofNat]
    refine (mul_le_mul_of_nonneg_left (hv.1 _ hz) (sq_nonneg r)).trans ?_
    rw [mul_left_comm,← mul_pow,affine_distance hr',mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _)
        ((le_add_of_nonneg_left zero_le_one).trans (hg z hz)) 2) hD
  | succ n ih =>
    refine Sym.succ_iff.mpr ⟨ih hQ.restrict,dilate.diff hQ.diff _ _ _,fun i => ?_⟩
    rw [dir_dilate hQ.diff,show r^2/r=r by field_simp]
    have h := hQ.derivative i
    rw [mul_one] at h
    exact (linear_sym hK hr hD hw hg h (hv.2 i)).mono hw (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left (le_self_pow₀ hK (by decide)) hD)

theorem quadratic.scaled (hK : 1 ≤ K) (hL : 1 ≤ L) (hD : 0 ≤ D)
    (hw : ∀ z ∈ affine (√L) y ⁻¹' S, 1 ≤ W z)
    (hg : ∀ z ∈ affine (√L) y ⁻¹' S, 1 + ‖z‖ ≤ K*W z)
    (hQ : Jet S 1 n D Q) (hv : quadratic S y D Q) :
    Sym (affine (√L) y ⁻¹' S) W 2 (D*K^2) n (dilate (√L) y L Q) := by
  have h := quadratic_sym hK (Real.one_le_sqrt.mpr hL) hD hw hg hQ hv
  rwa [Real.sq_sqrt (zero_le_one.trans hL)] at h

end Flandrin.OpposingTemporal.Stationary
