module
public import Bound
public import Orientation

@[expose] public section
namespace Flandrin
open Matrix Finset
open scoped BigOperators
noncomputable section
def rsgn : ℝ →* ℝ where
  toFun x := x / |x|
  map_one' := by norm_num
  map_mul' x y := by simp only [abs_mul]; ring
theorem rsgn_sub (x y : ℝ) : rsgn (x-y) = orient x y := by
  change (x-y)/|x-y| = _
  rcases lt_trichotomy x y with h|rfl|h
  · simp [orient,h,not_lt_of_gt h,abs_of_neg (sub_neg.mpr h)]
    apply (div_eq_iff (sub_pos.mpr h).ne').mpr; ring
  · simp [orient]
  · simp [orient,h,abs_of_pos (sub_pos.mpr h),(sub_pos.mpr h).ne']
def dimSign : ℕ → ℝ :=
  Nat.rec (motive := fun _ => ℝ) 1 (fun n prev => (-1 : ℝ)^n * prev)
theorem dimSign_zero : dimSign 0 = 1 := rfl
theorem dimSign_succ (n : ℕ) : dimSign (n+1) = (-1:ℝ)^n * dimSign n := rfl
theorem dimSign_sq (n : ℕ) : dimSign n * dimSign n = 1 := by
  induction n with
  | zero => simp [dimSign_zero]
  | succ n ih =>
    have h : (-1:ℝ)^n * (-1)^n = 1 := by rw [←mul_pow]; norm_num
    change ((-1:ℝ)^n*dimSign n)*((-1:ℝ)^n*dimSign n)=1
    linear_combination (dimSign n)^2*h+ih
/-- Exact conventional sign converting the standard real Vandermonde
normalization to new-clock-first list orientation, including ties. -/
theorem vandermonde_orientation {n : ℕ} (x : Fin n → ℝ) :
    vSign x = dimSign n * orientation (List.ofFn x) := by
  induction n with
  | zero => simp [vSign,dimSign_zero,orientation_nil]
  | succ n ih =>
    have hd : (vandermonde x).det = (∏ j : Fin n, (x j.succ-x 0)) *
        (vandermonde (x ∘ Fin.succ)).det := by
      simp only [det_vandermonde,Fin.prod_univ_succ,Fin.Ioi_zero_eq_map,Finset.prod_map,
        Fin.coe_succEmb,Fin.prod_Ioi_succ,Function.comp_apply]
    change rsgn (vandermonde x).det = _
    rw [hd,map_mul,map_prod]
    change _ * vSign (x ∘ Fin.succ) = _
    rw [ih, List.ofFn_succ]
    simp only [orientation_cons,parity,List.map_ofFn,List.prod_ofFn,dimSign_succ,Function.comp_apply,rsgn_sub]
    have hp : (∏ j : Fin n, orient (x j.succ) (x 0)) = (-1:ℝ)^n * ∏ j : Fin n,orient (x 0) (x j.succ) := by
      calc
        _ = ∏ j : Fin n, ((-1:ℝ)*orient (x 0) (x j.succ)) := Finset.prod_congr rfl fun i _ => by rw [orient_swap (x i.succ) (x 0)]; ring
        _ = _ := by rw [Finset.prod_mul_distrib]; simp
    rw [hp]
    simp only [Function.comp_def]
    ring
#print axioms vandermonde_orientation
end
end Flandrin
