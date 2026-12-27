module
public import Wave

@[expose] public section

/-!
# Ordered determinant integrals and labeled clocks

OUR-ADAPTATION of the ordered density and clock insertion in Lemmas 2.2-2.3
of `expanded/integrated-draft/manuscript.tex` at
37937ab3fd8f2eaefcfdee99b09dd80ef641270f. The determinant here includes
the rates. The clock list uses front insertion, so the two unnormalized
integrals both acquire `dimSign n`. Their ratio cancels that sign.
-/

namespace Flandrin

open MeasureTheory Set Matrix Finset
noncomputable section

/-- The determinant in the ordered exponential density, including its row factors. -/
def chamberDet {n : ℕ} (a x : Fin n → ℝ) : ℝ :=
  (Matrix.of fun i j => a i * Real.exp (-(a i * x j))).det

theorem chamberDet_eq {n : ℕ} (a x : Fin n → ℝ) :
    chamberDet a x = (∏ i, a i) * (eAlt a x).det :=
  Matrix.det_mul_column a (eAlt a x)

/-- An invariant integrand vanishing at ties splits into one copy per chamber.
The proof is pointwise, including tuples with repeated entries. -/
private theorem chamber_partition {n : ℕ} (g : (Fin n → ℝ) → ℝ)
    (hi : Integrable g (orthant n))
    (hs : ∀ (σ : Equiv.Perm (Fin n)) x, g (x ∘ σ) = g x)
    (hz : ∀ x, ¬ Function.Injective x → g x = 0) :
    (∫ x, g x ∂orthant n) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ∫ x in chamber n, g x ∂orthant n := by
  classical
  let S (σ : Equiv.Perm (Fin n)) := (fun x : Fin n → ℝ => x ∘ σ) ⁻¹' chamber n
  have hm (σ : Equiv.Perm (Fin n)) : MeasurableSet (S σ) :=
    (measurable_chamber n).preimage (Measurable.of_eval fun i => measurable_pi_apply (σ i))
  have split (x : Fin n → ℝ) : (∑ σ, (S σ).indicator g x) = g x := by
    by_cases hx : Function.Injective x
    · have hsort : x ∈ S (Tuple.sort x) :=
        (Tuple.monotone_sort x).strictMono_of_injective (hx.comp (Tuple.sort x).injective)
      rw [Finset.sum_eq_single_of_mem (Tuple.sort x) (mem_univ _), indicator_of_mem hsort]
      intro σ _ hσ
      apply indicator_of_notMem
      intro hmem
      have hmono : StrictMono (x ∘ σ) := hmem
      have he := Tuple.comp_sort_eq_comp_iff_monotone.mpr hmono.monotone
      exact hσ (Equiv.Perm.ext fun i => hx (congrFun he i))
    · have hx0 := hz x hx
      simp [Set.indicator, hx0]
  have piece (σ : Equiv.Perm (Fin n)) :
      (∫ x, (S σ).indicator g x ∂orthant n) = ∫ x in chamber n, g x ∂orthant n := by
    rw [← integral_indicator (measurable_chamber n), ← orthant_comp_perm σ ((chamber n).indicator g)]
    apply integral_congr_ae
    filter_upwards with x
    by_cases h : x ∘ σ ∈ chamber n
    · rw [indicator_of_mem h, indicator_of_mem (show x ∈ S σ from h), hs]
    · rw [indicator_of_notMem h, indicator_of_notMem (show x ∉ S σ from h)]
  calc
    _ = ∫ x, ∑ σ, (S σ).indicator g x ∂orthant n := by simp_rw [split]
    _ = _ := by
      rw [integral_finsetSum _ (fun σ _ => hi.indicator (hm σ))]
      simp [piece, nsmul_eq_mul]

/-- The unweighted alternant matches the Vandermonde orientation on labeled
positive coordinates. No distinctness condition on the rates is used. -/
theorem chamber_eAlt_identity {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (f : (Fin n → ℝ) → ℝ) (hm : Measurable f) (B : ℝ) (hb : ∀ x, |f x| ≤ B)
    (hs : ∀ (σ : Equiv.Perm (Fin n)) x, f (x ∘ σ) = f x) :
    (∫ x in chamber n, f x * (eAlt a x).det ∂orthant n) =
      ∫ x, (f x * vSign x) * baseKernel a x ∂orthant n := by
  let g (x : Fin n → ℝ) := (f x * vSign x) * (eAlt a x).det
  have hbound (x : Fin n → ℝ) : |f x * vSign x| ≤ B := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (vSign_bound x)).trans (hb x)
  have hi : Integrable g (orthant n) :=
    (det_integrable a ha).bdd_mul (hm.mul vSign_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hbound x)
  have hinv (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) : g (x ∘ σ) = g x := by
    unfold g
    rw [hs, vSign_perm, eAlt_perm]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hz (x : Fin n → ℝ) (hx : ¬ Function.Injective x) : g x = 0 := by
    have h : (vandermonde x).det = 0 := not_ne_iff.mp (mt det_vandermonde_ne_zero_iff.mp hx)
    simp [g, vSign, h]
  have hf := orthant_antisym a ha (fun x => f x * vSign x) (hm.mul vSign_meas) B hbound
    (fun σ x => by rw [hs, vSign_perm]; ring)
  have hc : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_pos.ne'
  calc
    _ = ∫ x in chamber n, g x ∂orthant n := by
      apply setIntegral_congr_fun (measurable_chamber n)
      intro x hx
      simp [g, vSign_chamber x hx]
    _ = _ := mul_left_cancel₀ hc ((chamber_partition g hi hinv hz).symm.trans hf)

/-- The exact passage from the printed ordered density to the independent
exponential clocks, including the front-insertion orientation sign. -/
theorem chamber_integral_identity {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (f : (Fin n → ℝ) → ℝ) (hm : Measurable f) (B : ℝ) (hb : ∀ x, |f x| ≤ B)
    (hs : ∀ (σ : Equiv.Perm (Fin n)) x, f (x ∘ σ) = f x) :
    (∫ x in chamber n, f x * chamberDet a x ∂orthant n) =
      dimSign n * (∫ x, f x * orientation (List.ofFn x) ∂expVector a) := by
  simp_rw [chamberDet_eq, mul_left_comm (f _) (∏ i, a i)]
  rw [integral_const_mul, chamber_eAlt_identity a ha f hm B hb hs, expVector_eval a ha]
  simp_rw [olist_sign, show ∀ x : Fin n → ℝ,
    f x * (dimSign n * vSign x) * baseKernel a x =
      dimSign n * (f x * vSign x * baseKernel a x) by intro x; ring]
  rw [integral_const_mul, mul_left_comm (dimSign n) (∏ i, a i), ← mul_assoc (dimSign n),
    dimSign_sq, one_mul]

theorem chamber_normalizer {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) :
    (∫ x in chamber n, chamberDet a x ∂orthant n) = dimSign n * Zclock a := by
  simpa only [one_mul, Zclock] using chamber_integral_identity a ha (fun _ => 1)
    measurable_const 1 (by simp) (fun _ _ => rfl)

theorem chamber_parity {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) (t : ℝ) :
    (∫ x in chamber n, (∏ j, orient t (x j)) * chamberDet a x ∂orthant n) =
      dimSign n * Zparity a t := by
  apply chamber_integral_identity a ha (fun x => ∏ j, orient t (x j)) _ 1
  · intro x
    rw [Finset.abs_prod]
    apply Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
    intro i _
    unfold orient
    split_ifs <;> norm_num
  · exact fun σ x => Equiv.prod_comp σ (fun i => orient t (x i))
  · apply Finset.measurable_prod
    intro j _
    apply Measurable.ite (measurableSet_lt (measurable_pi_apply j) measurable_const) measurable_const
    exact Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply j))
      measurable_const measurable_const

#print axioms chamberDet_eq
#print axioms chamber_eAlt_identity
#print axioms chamber_integral_identity
#print axioms chamber_normalizer
#print axioms chamber_parity

end
end Flandrin
