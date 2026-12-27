module
public import Chamber
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section
namespace Flandrin
open Set Matrix MeasureTheory
open scoped BigOperators
noncomputable section
def vSign {n : ℕ} (x : Fin n → ℝ) : ℝ := (vandermonde x).det / |(vandermonde x).det|
theorem vSign_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    vSign (x ∘ σ) = (Equiv.Perm.sign σ : ℤ) * vSign x := by
  have hv : vandermonde (x ∘ σ) = (vandermonde x).submatrix σ id := by rfl
  unfold vSign
  rw [hv,det_permute]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h,neg_div]
theorem eAlt_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (a x : Fin n → ℝ) :
    (eAlt a (x ∘ σ)).det = (Equiv.Perm.sign σ : ℤ) * (eAlt a x).det := by
  exact det_permute' σ (eAlt a x)
theorem vSign_chamber {n : ℕ} (x : Fin n → ℝ) (h : StrictMono x) : vSign x = 1 := by
  have hp : 0 < (vandermonde x).det := by
    rw [det_vandermonde]
    exact Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => sub_pos.mpr (h (Finset.mem_Ioi.mp hj))
  simp [vSign,abs_of_pos hp,hp.ne']
theorem vSign_mul_sorted {n : ℕ} (a x : Fin n → ℝ) (hx : Function.Injective x) :
    vSign x * (eAlt a x).det = (eAlt a (x ∘ Tuple.sort x)).det := by
  let σ := Tuple.sort x
  have hs : StrictMono (x ∘ σ) := (Tuple.monotone_sort x).strictMono_of_injective (hx.comp σ.injective)
  have hsg := vSign_perm σ x
  rw [vSign_chamber _ hs] at hsg
  change vSign x * (eAlt a x).det = (eAlt a (x ∘ σ)).det
  rw [eAlt_perm]
  congr 1
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h] at hsg ⊢ <;> linarith
/-- Antisymmetrization produces a density with a global weak sign even before
computing its mass. No permutation sorting measure partition is required. -/
theorem signed_det_two_points {n : ℕ} (a x y : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) :
    0 ≤ (vSign x * (eAlt a x).det) * (vSign y * (eAlt a y).det) := by
  by_cases hx : Function.Injective x
  · by_cases hy : Function.Injective y
    · rw [vSign_mul_sorted _ _ hx,vSign_mul_sorted _ _ hy]
      apply real_exp_chamber _ _ _ ha
      · exact (Tuple.monotone_sort x).strictMono_of_injective (hx.comp (Tuple.sort x).injective)
      · exact (Tuple.monotone_sort y).strictMono_of_injective (hy.comp (Tuple.sort y).injective)
    · have hz : (vandermonde y).det = 0 := by simpa only [← det_vandermonde_ne_zero_iff,not_not] using hy
      simp [vSign,hz]
  · have hz : (vandermonde x).det = 0 := by simpa only [← det_vandermonde_ne_zero_iff,not_not] using hx
    simp [vSign,hz]
theorem orthant_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (F : (Fin n → ℝ) → ℝ) :
    (∫ x, F (x ∘ σ) ∂orthant n) = ∫ x, F x ∂orthant n := by
  have h := measurePreserving_piCongrLeft (α:=fun _ : Fin n => ℝ)
    (fun _ => (volume : Measure ℝ).restrict (Ioi (0:ℝ))) σ.symm
  convert! h.integral_comp' F using 1
  apply integral_congr_ae
  filter_upwards with x
  congr 1
  funext i
  simp [Function.comp_apply,MeasurableEquiv.piCongrLeft,Equiv.piCongrLeft,Equiv.piCongrLeft']
#print axioms signed_det_two_points
#print axioms orthant_comp_perm
end
end Flandrin
