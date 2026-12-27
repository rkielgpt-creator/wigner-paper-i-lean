module
public import OrderedClocks

@[expose] public section

namespace Flandrin
open MeasureTheory

/-- The normalized determinant density, using the straight segment between
two ordered tuples and the Rolle argument for exponential sums. -/
theorem ordered_clock_density_direct {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (hd : Function.Injective a) :
    chamberProduct a ≠ 0 ∧
    IntegrableOn (fun x => chamberDet a x / chamberProduct a) (chamber n) (orthant n) ∧
    (∀ x ∈ chamber n, 0 < chamberDet a x / chamberProduct a) ∧
    (∫ x in chamber n, chamberDet a x / chamberProduct a ∂orthant n) = 1 := by
  have hp : chamberProduct a ≠ 0 := by
    unfold chamberProduct
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    exact div_ne_zero (sub_ne_zero.mpr (hd.ne (Finset.mem_Ioi.mp hj).ne))
      (add_pos (ha i) (ha j)).ne'
  have hnorm : (∫ x in chamber n, chamberDet a x ∂orthant n) = chamberProduct a :=
    ordered_chamber_normalization a ha hd
  have hne (x : Fin n → ℝ) (hx : StrictMono x) : chamberDet a x ≠ 0 := by
    rw [chamberDet_eq]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => (ha i).ne')
      (eAlt_det_ne_zero a x hd hx)
  refine ⟨hp, ?_, ?_, ?_⟩
  · simp only [chamberDet_eq]
    exact (((det_integrable a ha).const_mul (∏ i, a i)).div_const _).integrableOn
  · intro x hx
    rw [div_pos_iff, ← mul_pos_iff]
    refine lt_of_le_of_ne ?_ (mul_ne_zero (hne x hx) hp).symm
    rw [← hnorm, ← integral_const_mul]
    apply setIntegral_nonneg (measurable_chamber n)
    intro y hy
    let z (t : ℝ) (i : Fin n) := (1 - t) * x i + t * y i
    let D (t : ℝ) := chamberDet a x * chamberDet a (z t)
    have hc : Continuous D := by
      apply continuous_const.mul
      apply Continuous.matrix_det
      exact continuous_matrix fun i j => by simp only [Matrix.of_apply, z]; fun_prop
    have h0 : 0 ≤ D 0 := by simpa [D, z] using mul_self_nonneg (chamberDet a x)
    by_contra! h
    have h1 : D 1 ≤ 0 := by simpa [D, z] using h.le
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1)
      hc.continuousOn ⟨h1, h0⟩
    refine mul_ne_zero (hne x hx) (hne (z t) ?_) he
    intro i j hij
    rcases eq_or_lt_of_le ht.1 with hzero | hpos
    · simpa [z, ← hzero] using hx hij
    · exact add_lt_add_of_le_of_lt
        (mul_le_mul_of_nonneg_left (hx hij).le (sub_nonneg.mpr ht.2))
        (mul_lt_mul_of_pos_left (hy hij) hpos)
  · rw [integral_div, hnorm, div_self hp]

#print axioms ordered_clock_density_direct
end Flandrin
