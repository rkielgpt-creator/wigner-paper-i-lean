module
public import FixedCountTensor
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-! # The affine flow, exact cocycle and midpoint correction

The line integral along a translation is computed as a quadratic in the
line parameter. Compatibility proves the broken-line identity directly
and fixes the sign of the scalar cubic in the Weyl symbol.
-/
noncomputable section
namespace Flandrin.FixedCount.FlatData
open Matrix MeasureTheory
open scoped Matrix
variable {ι : Type*} {n : ℕ} [Fintype ι] (D : FlatData ι n)

def form (t : ι → ℝ) (x y : Vec n) : ℝ := x ⬝ᵥ (D.matrix t *ᵥ y)
def linear (t : ι → ℝ) (x : Vec n) : ℝ := ∑ i, t i * (D.b i ⬝ᵥ x)
def base (t : ι → ℝ) : ℝ := ∑ i, t i * D.c i
def energy (t : ι → ℝ) (x : Vec n) : ℝ := D.form t x x + D.linear t x + D.base t

theorem form_sum (t : ι → ℝ) (x y : Vec n) :
    D.form t x y = ∑ i, t i * (x ⬝ᵥ (D.B i *ᵥ y)) := by
  simp only [form,matrix,Matrix.sum_mulVec,dotProduct_sum,Matrix.smul_mulVec,
    dotProduct_smul,smul_eq_mul]

theorem energy_sum (t : ι → ℝ) (x : Vec n) :
    D.energy t x = ∑ i, t i * (x ⬝ᵥ (D.B i *ᵥ x) + D.b i ⬝ᵥ x + D.c i) := by
  simp only [energy,form_sum,linear,base,mul_add,Finset.sum_add_distrib]

theorem form_sym (t : ι → ℝ) (x y : Vec n) : D.form t x y = D.form t y x := by
  rw [form_sum, form_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [D.sym_pair i]

theorem form_shift (t s : ι → ℝ) (x : Vec n) :
    D.form t x (D.shift s) = D.form s x (D.shift t) := by
  simp only [D.form_sum, shift, Matrix.mulVec_sum, Matrix.mulVec_smul,
    dotProduct_sum, dotProduct_smul, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [(D.compat i j).1]
  ring

theorem linear_shift (t s : ι → ℝ) :
    D.linear t (D.shift s) = D.linear s (D.shift t) := by
  simp only [linear, shift, dotProduct_sum, dotProduct_smul, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [dotProduct_comm (D.b j),dotProduct_comm (D.b i),(D.compat i j).2]
  ring

theorem shift_add (t s : ι → ℝ) : D.shift (t+s) = D.shift t + D.shift s := by
  simp [shift,add_smul, Finset.sum_add_distrib]

theorem form_add (t s : ι → ℝ) (x y : Vec n) :
    D.form (t+s) x y = D.form t x y + D.form s x y := by
  simp only [form_sum, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem form_first (t : ι → ℝ) (x y z : Vec n) :
    D.form t (x+y) z = D.form t x z + D.form t y z := add_dotProduct _ _ _

theorem form_second (t : ι → ℝ) (x y z : Vec n) :
    D.form t x (y+z) = D.form t x y + D.form t x z := by
  rw [form, Matrix.mulVec_add, dotProduct_add]; rfl

theorem linear_add (t s : ι → ℝ) (x : Vec n) :
    D.linear (t+s) x = D.linear t x + D.linear s x := by
  simp only [linear, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem linear_second (t : ι → ℝ) (x y : Vec n) :
    D.linear t (x+y) = D.linear t x + D.linear t y := by
  simp only [linear, dotProduct_add, mul_add, Finset.sum_add_distrib]

theorem base_add (t s : ι → ℝ) : D.base (t+s) = D.base t + D.base s := by
  simp only [base, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem energy_line (t : ι → ℝ) (x y : Vec n) (u : ℝ) :
    D.energy t (x-u • y) = D.energy t x -
      (2 * D.form t x y + D.linear t y) * u + D.form t y y * u^2 := by
  have e : D.linear t (x-u • y) = D.linear t x - D.linear t y * u := by
    simp only [linear, dotProduct_sub, dotProduct_smul, smul_eq_mul, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have f : D.form t (x-u • y) (x-u • y) =
      D.form t x x - 2 * D.form t x y * u + D.form t y y * u^2 := by
    have eq := D.form_sym t y x
    unfold form at eq ⊢
    simp only [Matrix.mulVec_sub,Matrix.mulVec_smul,sub_dotProduct,smul_dotProduct,
      dotProduct_sub,dotProduct_smul,smul_eq_mul,eq]
    ring
  rw [energy, e, f, energy]
  ring

/-- Exact value of the phase averaged over the unit line segment. -/
def action (t : ι → ℝ) (x : Vec n) : ℝ :=
  D.energy t x - D.form t x (D.shift t) - D.linear t (D.shift t) / 2 +
    D.form t (D.shift t) (D.shift t) / 3

theorem action_integral (t : ι → ℝ) (x : Vec n) :
    D.action t x = ∫ u in (0:ℝ)..1, D.energy t (x - u • D.shift t) := by
  simp_rw [energy_line]
  let a := D.energy t x
  let b := 2 * D.form t x (D.shift t) + D.linear t (D.shift t)
  let c := D.form t (D.shift t) (D.shift t)
  have ha : IntervalIntegrable (fun _ : ℝ => a) volume 0 1 := intervalIntegrable_const
  have hb : IntervalIntegrable (fun u : ℝ => b*u) volume 0 1 :=
    (by fun_prop : Continuous (fun u : ℝ => b*u)).intervalIntegrable _ _
  have hc : IntervalIntegrable (fun u : ℝ => c*u^2) volume 0 1 :=
    (by fun_prop : Continuous (fun u : ℝ => c*u^2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (ha.sub hb) hc, intervalIntegral.integral_sub ha hb,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  dsimp [a,b,c,action]
  norm_num
  ring

theorem action_midpoint (t : ι → ℝ) (x : Vec n) :
    D.energy t (x - (1/2:ℝ) • D.shift t) = D.action t x - D.cubic t := by
  rw [energy_line, action, show D.cubic t = D.form t (D.shift t) (D.shift t) / 12 from rfl]
  ring

theorem action_add (t s : ι → ℝ) (x : Vec n) :
    D.action (t+s) x = D.action t x + D.action s (x-D.shift t) := by
  have e : D.energy s (x-D.shift t) = D.energy s x -
      (2 * D.form s x (D.shift t) + D.linear s (D.shift t)) +
      D.form s (D.shift t) (D.shift t) := by
    simpa using D.energy_line s x (D.shift t) 1
  have f : D.form s (x-D.shift t) (D.shift s) =
      D.form s x (D.shift s) - D.form s (D.shift t) (D.shift s) :=
    sub_dotProduct _ _ _
  unfold action
  rw [e,f]
  simp only [energy,form_add,shift_add,form_first,form_second,linear_add,
    linear_second,base_add]
  have h₁ := D.form_shift s t x
  have h₂ := D.linear_shift s t
  have h₃ := D.form_shift s t (D.shift t)
  have h₄ := D.form_shift t s (D.shift s)
  have h₅ := D.form_sym s (D.shift s) (D.shift t)
  have h₆ := D.form_sym t (D.shift s) (D.shift t)
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

#print axioms action_integral
#print axioms action_midpoint
#print axioms action_add
end Flandrin.FixedCount.FlatData
