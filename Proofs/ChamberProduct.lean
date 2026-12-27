module
public import Wave

@[expose] public section

/-!
# Ordered clock normalization, with the paper's determinant sign

The labeled clock formula uses (later rate − earlier rate) in the numerator.
Move one negative sign from each pair into the orientation factor. The
empty product is one, also for n = 0.
-/
namespace Flandrin
noncomputable section

def chamberProduct {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  ∏ i, ∏ j ∈ Finset.Ioi i, (a i - a j) / (a i + a j)

theorem chamberProduct_eq {n : ℕ} (a : Fin n → ℝ) :
    chamberProduct a = dimSign n * Zprod (List.ofFn a) := by
  induction n with
  | zero => simp [chamberProduct, dimSign_zero, Zprod_nil]
  | succ n ih =>
    have hr : (∏ j : Fin n, (a 0 - a j.succ) / (a 0 + a j.succ)) =
        (-1 : ℝ)^n * gapRow (a 0) (List.ofFn (a ∘ Fin.succ)) := by
      simp only [gapRow, List.map_ofFn, List.prod_ofFn, Function.comp_apply, dGap]
      calc
        _ = ∏ j : Fin n, (-1 : ℝ) * ((a j.succ - a 0) / (a j.succ + a 0)) := by
          apply Finset.prod_congr rfl
          intro j _
          rw [add_comm (a j.succ) (a 0), neg_one_mul, ← neg_div, neg_sub]
        _ = _ := by rw [Finset.prod_mul_distrib]; simp
    have hs : chamberProduct a =
        (∏ j : Fin n, (a 0 - a j.succ) / (a 0 + a j.succ)) *
          chamberProduct (a ∘ Fin.succ) := by
      simp only [chamberProduct, Fin.prod_univ_succ, Fin.Ioi_zero_eq_map, Finset.prod_map,
        Fin.coe_succEmb, Fin.prod_Ioi_succ, Function.comp_apply]
    rw [hs, hr, ih, List.ofFn_succ]
    simp only [Zprod_cons, dimSign_succ, Function.comp_def]
    ring

theorem chamberProduct_clock {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (hd : Function.Injective a) :
    chamberProduct a = dimSign n * Zclock a := by
  rw [chamberProduct_eq, Zclock_eq_product a ha hd]

#print axioms chamberProduct_eq
#print axioms chamberProduct_clock
end
end Flandrin
