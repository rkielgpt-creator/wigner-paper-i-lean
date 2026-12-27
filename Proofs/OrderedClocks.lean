module
public import ChamberIdentity
public import ChamberPositive
public import ChamberProduct
public import CascadeParity

@[expose] public section

/-!
# Lemmas 2.2 and 2.3 of the integrated manuscript

The measure on the chamber is Lebesgue measure restricted to the positive
orthant and the strict ordering. The sign introduced by changing the clock
order affects the determinant integral and its parity numerator equally.
-/
namespace Flandrin
open MeasureTheory
noncomputable section
variable {n : ℕ}

/-- All row factors included, with the printed convention i < j. -/
theorem ordered_chamber_normalization (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (hd : Function.Injective a) :
    (∫ x in chamber n, chamberDet a x ∂orthant n) =
      ∏ i, ∏ j ∈ Finset.Ioi i, (a i - a j) / (a i + a j) :=
  (chamber_normalizer a ha).trans (chamberProduct_clock a ha hd).symm

private theorem dimSign_ne (n : ℕ) : dimSign n ≠ 0 := by
  intro h
  simpa [h] using dimSign_sq n

theorem ordered_clock_density (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (hd : Function.Injective a) :
    chamberProduct a ≠ 0 ∧
    IntegrableOn (fun x => chamberDet a x / chamberProduct a) (chamber n) (orthant n) ∧
    (∀ x ∈ chamber n, 0 < chamberDet a x / chamberProduct a) ∧
    (∫ x in chamber n, chamberDet a x / chamberProduct a ∂orthant n) = 1 := by
  have hp : chamberProduct a ≠ 0 := by
    rw [chamberProduct_clock a ha hd]
    exact mul_ne_zero (dimSign_ne n) (Zclock_ne_zero a ha hd)
  have hnorm : (∫ x in chamber n, chamberDet a x ∂orthant n) = chamberProduct a :=
    ordered_chamber_normalization a ha hd
  refine ⟨hp, ?_, ?_, ?_⟩
  · simp only [chamberDet_eq]
    exact (((det_integrable a ha).const_mul (∏ i, a i)).div_const _).integrableOn
  · intro x hx
    have hbase := hnorm
    simp only [chamberDet_eq, integral_const_mul] at hbase
    have hnz : (∫ y in chamber n, (eAlt a y).det ∂orthant n) ≠ 0 := by
      intro h
      exact hp (hbase.symm.trans (by rw [h, mul_zero]))
    have hprod : (∏ i, a i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (ha i).ne'
    rw [chamberDet_eq, ← hbase, mul_div_mul_left _ _ hprod]
    exact eAlt_density_pos a x ha hd hx hnz
  · rw [integral_div, hnorm, div_self hp]

/-- Pointwise identity, including ties, the empty list, and t = 0. -/
theorem ordered_clock_insertion (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (hd : Function.Injective a) (t : ℝ) (ht : 0 ≤ t) :
    cascade n a t = ∫ x in chamber n,
      (∏ j, Real.sign (t - x j)) * (chamberDet a x / chamberProduct a) ∂orthant n := by
  simp only [← orient_eq_sign, ← mul_div_assoc]
  rw [integral_div, chamber_parity a ha t, chamberProduct_clock a ha hd,
    mul_div_mul_left _ _ (dimSign_ne n)]
  exact cascade_eq_parity a ha hd t ht

#print axioms ordered_chamber_normalization
#print axioms ordered_clock_density
#print axioms ordered_clock_insertion
end
end Flandrin
