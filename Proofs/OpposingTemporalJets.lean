module
public import OpposingTemporalScaling

@[expose] public section

/-!
From bounds C p^k on ordinary mixed partial derivatives to scaled symbols.
Only p ≤ √L is needed for this step. The lower bound on the gradient and
the regularity of its higher derivatives are treated separately.
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set
open Flandrin.OpposingCutoff

def Jet (S : Set Plane) (p : ℝ) : ℕ → ℝ → Scalar → Prop :=
  Nat.rec (motive := fun _ => ℝ → Scalar → Prop)
    (fun C f => Continuous f ∧ ∀ z ∈ S, ‖f z‖ ≤ C)
    (fun _ rec C f => rec C f ∧ Differentiable ℝ f ∧ ∀ i, rec (C*p) (dir i f))

variable {S : Set Plane} {C p r k : ℝ} {n : ℕ} {f : Scalar} {W : Plane → ℝ} {y : Plane}

theorem Jet.zero_iff : Jet S p 0 C f ↔
    Continuous f ∧ ∀ z ∈ S, ‖f z‖ ≤ C := Iff.rfl

theorem Jet.succ_iff : Jet S p (n+1) C f ↔
    Jet S p n C f ∧ Differentiable ℝ f ∧ ∀ i, Jet S p n (C*p) (dir i f) := Iff.rfl

theorem Jet.restrict (hf : Jet S p (n+1) C f) : Jet S p n C f := (succ_iff.mp hf).1

theorem Jet.diff (hf : Jet S p (n+1) C f) : Differentiable ℝ f := (succ_iff.mp hf).2.1

theorem Jet.derivative (hf : Jet S p (n+1) C f) (i : Bool) : Jet S p n (C*p) (dir i f) :=
  (succ_iff.mp hf).2.2 i

theorem Jet.cont (hf : Jet S p n C f) : Continuous f := by
  cases n with
  | zero => exact (zero_iff.mp hf).1
  | succ _ => exact hf.diff.continuous

theorem affine_derivative (r : ℝ) (y z : Plane) :
    HasFDerivAt (affine r y) (r⁻¹ • ContinuousLinearMap.id ℝ Plane) z :=
  ((hasFDerivAt_id (𝕜:=ℝ) z).const_smul r⁻¹).const_add y

def dilate (r : ℝ) (y : Plane) (k : ℝ) (f : Scalar) : Scalar :=
  fun z => (k:ℂ) * f (affine r y z)

theorem dilate.diff (hf : Differentiable ℝ f) (r : ℝ) (y : Plane) (k : ℝ) :
    Differentiable ℝ (dilate r y k f) :=
  (hf.comp (fun z => (affine_derivative r y z).differentiableAt)).const_mul _

theorem dir_dilate (hf : Differentiable ℝ f) (r : ℝ) (y : Plane) (k : ℝ) (i : Bool) :
    dir i (dilate r y k f) = dilate r y (k/r) (dir i f) := by
  funext z
  have h := (hf _).hasFDerivAt.comp z (affine_derivative r y z)
  have h' := fderiv_const_mul h.differentiableAt (k:ℂ)
  change fderiv ℝ (fun w => (k:ℂ) * (f ∘ affine r y) w) z (axis i) = _
  rw [h',h.fderiv]
  simp [dilate,dir,Complex.real_smul]
  ring

theorem Jet.scaled (hf : Jet S p n C f) (hC : 0 ≤ C) (hp : 0 ≤ p) (hpr : p ≤ r)
    (hr : 0 < r) (hk : 0 ≤ k) (y : Plane) {W : Plane → ℝ}
    (hw : ∀ z ∈ affine r y ⁻¹' S, 1 ≤ W z) :
    Sym (affine r y ⁻¹' S) W 0 (k*C) n (dilate r y k f) := by
  induction n generalizing C k f with
  | zero =>
    refine Sym.zero_iff.mpr ⟨continuous_const.mul (hf.cont.comp (affine_continuous r y)),
      fun z hz => ?_⟩
    rw [dilate,norm_mul,Complex.norm_of_nonneg hk,zpow_zero,mul_one]
    exact mul_le_mul_of_nonneg_left ((zero_iff.mp hf).2 _ hz) hk
  | succ n ih =>
    refine Sym.succ_iff.mpr ⟨ih hf.restrict hC hk,dilate.diff hf.diff _ _ _,fun i => ?_⟩
    rw [dir_dilate hf.diff]
    refine (ih (hf.derivative i) (mul_nonneg hC hp) (by positivity)).mono hw le_rfl
      (by positivity) ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ hr,← mul_assoc]
    exact mul_le_mul_of_nonneg_left hpr (by positivity)

theorem Jet.amp (hf : Jet S p n C f) (hC : 0 ≤ C) (hp : 0 ≤ p) (hpr : p ≤ r)
    (hr : 0 < r) (y : Plane) {W : Plane → ℝ}
    (hw : ∀ z ∈ affine r y ⁻¹' S, 1 ≤ W z) :
    Sym (affine r y ⁻¹' S) W 0 C n (f ∘ affine r y) := by
  have h := hf.scaled hC hp hpr hr zero_le_one y hw
  rw [show dilate r y 1 f = f ∘ affine r y by funext z; simp [dilate],one_mul] at h
  exact h

end Flandrin.OpposingTemporal.Stationary
