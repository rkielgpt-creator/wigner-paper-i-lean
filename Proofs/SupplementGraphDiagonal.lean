module
public import WignerSupplementOscillatorGraphDot
public import WignerSupplementPhysicalOscillatorAxisDot
public import WignerSupplementAuthorWilliamsonFrameDot

@[expose] public section

/-! # Williamson energies on the oscillator graph domain

Use the coefficients of Hf for the domain coordinate vector. In this
model a positive linear combination of the one-coordinate oscillators
acts by the ratio of its energy to the isotropic energy.
-/

noncomputable section
namespace Flandrin.Graph
open Wigner.SupplementPV FixedCount.Oscillator
open scoped ComplexInnerProductSpace

variable {d : ℕ} {c C : ℝ}

def energy (a : Fin d → ℝ) (k : Fin d → ℕ) : ℝ :=
  ∑ i, (2 * (k i : ℝ) + 1) * a i

def ratio (a : Fin d → ℝ) (k : Fin d → ℕ) :=
  energy a k / oscillatorWeightDot d k

theorem ratio_bounds (hd : 0 < d) {a : Fin d → ℝ} (h : ∀ i, c ≤ a i ∧ a i ≤ C)
    (k : Fin d → ℕ) : c ≤ ratio a k ∧ ratio a k ≤ C := by
  have he : oscillatorWeightDot d k = ∑ i, (2 * (k i:ℝ) + 1) := by
    unfold oscillatorWeightDot
    simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_one]
    push_cast
    rfl
  have hp := zero_lt_one.trans_le (oscillatorWeight_ge_one_dot d hd k)
  rw [ratio,le_div_iff₀ hp,div_le_iff₀ hp,he,Finset.mul_sum,Finset.mul_sum,energy]
  constructor
  · exact Finset.sum_le_sum fun i _ => by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (h i).1 (by positivity)
  · exact Finset.sum_le_sum fun i _ => by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (h i).2 (by positivity)

def Diagonal (b : (Fin d → ℕ) → ℝ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ k, 0 ≤ b k ∧ b k ≤ C

variable {b : (Fin d → ℕ) → ℝ}

theorem Diagonal.coord (h : Diagonal b C) (v : FockH d) (k : Fin d → ℕ) :
    ‖(b k:ℂ) * v k‖ ≤ ‖((C:ℂ) • v) k‖ := by
  change ‖(b k:ℂ) * v k‖ ≤ ‖(C:ℂ) * v k‖
  simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (h.2 k).1,Real.norm_of_nonneg h.1]
  exact mul_le_mul_of_nonneg_right (h.2 k).2 (norm_nonneg _)

def Diagonal.linear (h : Diagonal b C) : FockH d →ₗ[ℂ] FockH d where
  toFun v := ⟨fun k => (b k:ℂ) * v k, ((C:ℂ) • v).memℓp.mono' (h.coord v)⟩
  map_add' v w := by ext k;exact mul_add _ _ _
  map_smul' z v := by ext k;exact mul_left_comm _ _ _

theorem Diagonal.linear_bound (h : Diagonal b C) (v : FockH d) :
    ‖h.linear v‖ ≤ C * ‖v‖ :=
  (lp.norm_mono (by norm_num) (h.coord v)).trans_eq
    (by rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg h.1])

def Diagonal.operator (h : Diagonal b C) : FockH d →L[ℂ] FockH d :=
  h.linear.mkContinuous C h.linear_bound

theorem Diagonal.apply (h : Diagonal b C) (v : FockH d) (k : Fin d → ℕ) :
    h.operator v k = (b k:ℂ) * v k := rfl

structure Elliptic (b : (Fin d → ℕ) → ℝ) (c C : ℝ) : Prop where
  left : 0 < c
  order : c ≤ C
  coeff : ∀ k, c ≤ b k ∧ b k ≤ C

theorem Elliptic.forward (h : Elliptic b c C) : Diagonal b C :=
  ⟨h.left.le.trans h.order,fun k => ⟨h.left.le.trans (h.coeff k).1,(h.coeff k).2⟩⟩

theorem Elliptic.backward (h : Elliptic b c C) : Diagonal (fun k => (b k)⁻¹) c⁻¹ :=
  ⟨inv_nonneg.mpr h.left.le,fun k =>
    ⟨inv_nonneg.mpr (h.forward.2 k).1,inv_anti₀ h.left (h.coeff k).1⟩⟩

def Elliptic.equiv (h : Elliptic b c C) : FockH d ≃L[ℂ] FockH d where
  toLinearEquiv := {
    toFun := h.forward.operator
    invFun := h.backward.operator
    left_inv := fun v => by
      ext k
      have hp : 0 < b k := h.left.trans_le (h.coeff k).1
      rw [Diagonal.apply,Diagonal.apply,Complex.ofReal_inv,←mul_assoc,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hp.ne'),one_mul]
    right_inv := fun v => by
      ext k
      have hp : 0 < b k := h.left.trans_le (h.coeff k).1
      rw [Diagonal.apply,Diagonal.apply,Complex.ofReal_inv,←mul_assoc,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hp.ne'),one_mul]
    map_add' := h.forward.operator.map_add
    map_smul' := h.forward.operator.map_smul }
  continuous_toFun := h.forward.operator.continuous
  continuous_invFun := h.backward.operator.continuous

theorem Elliptic.inverse_bound (h : Elliptic b c C) (v : FockH d) :
    ‖h.equiv.symm v‖ ≤ c⁻¹ * ‖v‖ := h.backward.linear_bound v

#print axioms ratio_bounds
#print axioms Elliptic.inverse_bound
end Flandrin.Graph
