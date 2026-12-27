module
public import Mathlib.Analysis.InnerProductSpace.Orthonormal

@[expose] public section

/-!
# Bessel's inequality for equal-norm orthogonal families

OUR-ADAPTATION by Ryan Kielhorn's Lean team of the bounded planar team's
Hilbert-Schmidt estimate used in `walk.tex` (d453a6b7, lines 52-56).
-/

noncomputable section
namespace Wigner.Walk

/-- The normalization factor in the finite Bessel bound is the common
squared norm. The probe is in the first slot of the complex inner product. -/
theorem scaled_bessel {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} [DecidableEq ι] {c : ℝ} (hc : 0 < c) (v : ι → H)
    (hv : ∀ i j, inner ℂ (v i) (v j) = if i = j then (c : ℂ) else 0) (x : H) (s : Finset ι) :
    ∑ i ∈ s, ‖inner ℂ x (v i)‖ ^ 2 ≤ c * ‖x‖ ^ 2 := by
  let a := Real.sqrt c
  have ha : 0 < a := Real.sqrt_pos.mpr hc
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hsq : a ^ 2 = c := Real.sq_sqrt hc.le
  let w := fun i => (a : ℂ)⁻¹ • v i
  have hw : Orthonormal ℂ w := by
    refine orthonormal_iff_ite.mpr fun i j => ?_
    simp only [w, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal, hv]
    split
    · rw [← mul_assoc, ← sq, inv_pow, ← Complex.ofReal_pow, hsq,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hc.ne')]
    · rw [mul_zero, mul_zero]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (hw.sum_inner_products_le (s := s) x) hc.le)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : v i = (a : ℂ) • w i := (smul_inv_smul₀ ha' _).symm
  rw [hi, inner_smul_right, norm_mul, mul_pow, Complex.norm_of_nonneg ha.le, hsq,
    norm_inner_symm x]

#print axioms scaled_bessel
end Wigner.Walk
