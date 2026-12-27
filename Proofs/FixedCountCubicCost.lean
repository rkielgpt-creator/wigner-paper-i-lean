module
public import FixedCountBoxEstimate

@[expose] public section

/-! # First differences of the cubic and oscillator phases -/
noncomputable section
namespace Flandrin.FixedCount.Difference
open MeasureTheory Set WignerPaperIFixedEuler Augmented Oscillator Oscillation

variable {ρ ι : Type*} [Fintype ρ] [Fintype ι]

/-- The scale convention allows a column whose upper truncation is at most one
to have both weights below one. -/
structure Normal (T : ι → ι → ι → ℝ) (E : ρ → ℝ) (a : ρ → ι → ℝ) (U : ι → ℝ) : Prop where
  energy : ∀ i, 1 ≤ E i
  nonneg : ∀ i j, 0 ≤ a i j
  tau : ∀ i, 0 ≤ T i i i
  tensor : ∀ i j k, |T i j k| ≤ 4
  square : ∀ j, columnSq a j ≤ 1
  cube : ∀ j, cubicWeight E a (T j j j) j ≤ 1
  active : ∀ j, 1 < U j → columnSq a j = 1 ∨ cubicWeight E a (T j j j) j = 1

theorem triple_le {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    3*(x*y*z) ≤ x^3+y^3+z^3 := by
  have hp := mul_nonneg (show 0 ≤ x+y+z by positivity)
    (show 0 ≤ (x-y)^2+(y-z)^2+(z-x)^2 by positivity)
  linarith only [hp]

variable {T : ι → ι → ι → ℝ} {E : ρ → ℝ} {a : ρ → ι → ℝ} {U : ι → ℝ}

omit [Fintype ι] in
theorem Normal.triple (h : Normal T E a U) (j k l : ι) :
    ∑ i, E i * (a i j*a i k*a i l) ≤ 1 := by
  have hc (r : ι) : ∑ i, E i*(a i r)^3 ≤ 1 := by
    have hv := h.cube r
    unfold cubicWeight at hv
    linarith only [hv,h.tau r]
  have he : ∑ i, 3*(E i * (a i j*a i k*a i l)) ≤
      ∑ i, (E i*(a i j)^3+E i*(a i k)^3+E i*(a i l)^3) := by
    refine Finset.sum_le_sum fun i _ => ?_
    linarith only [mul_le_mul_of_nonneg_left (triple_le (h.nonneg i j) (h.nonneg i k)
      (h.nonneg i l)) (zero_le_one.trans (h.energy i))]
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib] at he
  linarith only [hc j,hc k,hc l,he]

theorem Normal.rowsSquare (h : Normal T E a U) (j : ι) :
    ∑ i, E i * a i j * (∑ k, a i k)^2 ≤ (Fintype.card ι:ℝ)^2 := by
  have he (i : ρ) : E i*a i j*(∑ k, a i k)^2 =
      ∑ k, ∑ l, E i*(a i j*a i k*a i l) := by
    simp only [sq,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  simp_rw [he]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _k : ι, ∑ _l : ι, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro k _
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun l _ => h.triple j k l
    _ = _ := by simp [sq]

theorem phi_lipschitz {x y R : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R) :
    |phi x-phi y| ≤ R^2 * |x-y| := by
  have hd (z : ℝ) (hz : z ∈ Icc (-R) R) : ‖deriv phi z‖ ≤ R^2 := by
    rw [(phi_hasDerivAt z).deriv,Real.norm_eq_abs,phi1,abs_of_nonneg
      (sub_nonneg.mpr (node_le_one _ _))]
    have he : 1-node 1 z = z^2 / (1+z^2) := by
      simp only [node,one_pow,mul_one]
      field_simp
      ring
    rw [he]
    exact (div_le_self (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))).trans
      ((sq_abs z).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hz) _))
  have h := (convex_Icc (-R) R).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (phi_hasDerivAt z).differentiableAt) hd (abs_le.mp hy) (abs_le.mp hx)
  simpa only [Real.norm_eq_abs] using h

theorem Normal.arg (h : Normal T E a U) {y : ι → ℝ} {R : ℝ} (hy : ∀ k, |y k| ≤ R) (i : ρ) :
    |rowArg a y i| ≤ (∑ k, a i k)*R := by
  rw [Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => by
    rw [abs_mul,abs_of_nonneg (h.nonneg i k)]
    exact mul_le_mul_of_nonneg_left (hy k) (h.nonneg i k))

theorem Normal.arctan_cost (h : Normal T E a U) (j : ι)
    {y z : ι → ℝ} {R d : ℝ} (hy : ∀ k, |y k| ≤ R) (hz : ∀ k, |z k| ≤ R)
    (he : ∀ i, rowArg a y i-rowArg a z i = a i j*d) :
    |(∑ i, E i*phi (rowArg a y i))-(∑ i, E i*phi (rowArg a z i))| ≤
      (Fintype.card ι:ℝ)^2 * (R^2*|d|) := by
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i, (E i*a i j*(∑ k, a i k)^2)*(R^2*|d|) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hp := zero_le_one.trans (h.energy i)
      rw [← mul_sub,abs_mul,abs_of_nonneg hp]
      apply (mul_le_mul_of_nonneg_left (phi_lipschitz (h.arg hy i) (h.arg hz i)) hp).trans_eq
      rw [he,abs_mul,abs_of_nonneg (h.nonneg i j)]
      ring
    _ ≤ _ := by rw [← Finset.sum_mul];exact mul_le_mul_of_nonneg_right (h.rowsSquare j) (by positivity)

#print axioms Normal.arctan_cost
end Flandrin.FixedCount.Difference
