module
public import OpposingTemporalSymbol

@[expose] public section

/-!
The reciprocal symbol bound is uniform in the support set. In particular
it applies to the denominator 1 + |∇P|² in repeated integration by parts.
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set

variable {S : Set Plane} {W : Plane → ℝ} {C D : ℝ} {n : ℕ} {f : Scalar}

theorem dir_inv (i : Bool) (hf : Differentiable ℝ f) (hz : ∀ z, f z ≠ 0) :
    dir i (f⁻¹) = -(dir i f * (f⁻¹*f⁻¹)) := by
  have he := dir_mul i hf (hf.inv hz)
  rw [show f*f⁻¹ = fun _ => 1 by funext z; exact mul_inv_cancel₀ (hz z),
    show dir i (fun _ => 1) = fun _ => 0 by funext z; simp [dir]] at he
  funext z
  have H := congrFun he z
  simp only [Pi.add_apply,Pi.mul_apply,Pi.inv_apply,Pi.neg_apply] at H ⊢
  have h := hz z
  apply (mul_left_cancel₀ h)
  rw [mul_neg,← mul_assoc (f z), mul_comm (f z) (dir i f z),
    mul_assoc (dir i f z),mul_inv_cancel_left₀ h]
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans H.symm)

def invCost (C D : ℝ) : ℕ → ℝ :=
  Nat.rec D (fun n K => K + 2^n*C*(2^n*K*K))

theorem invCost.nonneg (hC : 0 ≤ C) (hD : 0 ≤ D) (n : ℕ) : 0 ≤ invCost C D n := by
  induction n with
  | zero => exact hD
  | succ n ih =>
    change 0 ≤ invCost C D n + 2^n*C*(2^n*invCost C D n*invCost C D n)
    positivity

theorem Sym.inv (hf : Sym S W 2 C n f)
    (hw : ∀ z ∈ S, 1 ≤ W z) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hz : ∀ z, f z ≠ 0)
    (hlo : ∀ z ∈ S, ‖(f z)⁻¹‖ ≤ D * W z ^ (-2:ℤ)) :
    Sym S W (-2) (invCost C D n) n (f⁻¹) := by
  induction n with
  | zero => exact zero_iff.mpr ⟨hf.cont.inv₀ hz,hlo⟩
  | succ n ih =>
    have hu := ih hf.restrict
    have hK := invCost.nonneg hC hD n
    have hK' : 0 ≤ 2^n*C*(2^n*invCost C D n*invCost C D n) := by positivity
    refine succ_iff.mpr ⟨hu.mono hw le_rfl hK (le_add_of_nonneg_right hK'),hf.diff.inv hz,
      fun i => ?_⟩
    rw [dir_inv i hf.diff hz]
    have hv := (hf.derivative i).mul (hu.mul hu hw hK hK) hw hC (by positivity)
    exact hv.neg.mono hw (by norm_num) hK' (le_add_of_nonneg_left hK)

end Flandrin.OpposingTemporal.Stationary
