module
public import Localization
public import Mass
public import OrderedClocks

@[expose] public section

/-! Paper I, Proposition 2.3 and Lemmas 2.4, 2.5, 2.7 and 2.8. We use the physical
Wigner pairing and write the compression with the adjoint explicitly. -/
noncomputable section
namespace Flandrin
open MeasureTheory Set Filter
open scoped ComplexInnerProductSpace Topology

/-- All three conclusions of Proposition 2.3, including coalescing poles. -/
theorem allpass_proposition {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) :
    (∀ t : ℝ, 0 ≤ t → |cascade n a t| ≤ 1) ∧
    (0 < n → ∀ᶠ t in 𝓝[>] (0:ℝ), |cascade n a t| < 1) ∧
    ∀ s : ℝ, 0 < s →
      s * (∫ t : ℝ in Ioi 0, Real.exp (-(s*t)) * cascade n a t) =
        ∏ i, (a i-s)/(a i+s) := by
  refine ⟨allpass_step_bound n a ha, fun hn => nonempty_strict hn a ha, ?_⟩
  intro s hs
  have h := cascade_clock_transform a ha s hs
  rw [expLaw_avg s hs] at h
  unfold clockAvg at h
  simpa only [mul_assoc,integral_const_mul] using h

/-- Agreement with the sign convention of the labeled clocks. -/
theorem clock_orientation_sign {n : ℕ} (x : Fin n → ℝ) :
    orientation (List.ofFn x) =
      ∏ i, ∏ j ∈ Finset.Ioi i, Real.sign (x i - x j) := by
  induction n with
  | zero => simp [orientation_nil]
  | succ n ih =>
    rw [List.ofFn_succ,orientation_cons,ih]
    simp only [parity,List.map_ofFn,List.prod_ofFn,Function.comp_apply,orient_eq_sign,
      Fin.prod_univ_succ,Fin.Ioi_zero_eq_map,Finset.prod_map,Fin.coe_succEmb,
      Fin.prod_Ioi_succ]

private theorem clock_product_formula {n : ℕ} (a : Fin n → ℝ) :
    Zprod (List.ofFn a) =
      ∏ i, ∏ j ∈ Finset.Ioi i, (a j - a i)/(a j + a i) := by
  induction n with
  | zero => simp [Zprod_nil]
  | succ n ih =>
    rw [List.ofFn_succ,Zprod_cons,ih]
    simp only [gapRow,dGap,List.map_ofFn,List.prod_ofFn,Function.comp_apply,
      Fin.prod_univ_succ,Fin.Ioi_zero_eq_map,Finset.prod_map,Fin.coe_succEmb,
      Fin.prod_Ioi_succ]

/-- Lemma 2.4. Labels are indexed from zero. The map i.succAbove skips
the deleted label and retains the original order of the remaining clocks. -/
theorem clock_deletion_lemma {n : ℕ} (a : Fin (n+1) → ℝ) (ha : ∀ i, 0 < a i)
    (t s : ℝ) (ht : 0 ≤ t) (hs : 0 < s) :
    Zparity a t = (-1:ℝ)^(n+1) * Zclock a +
      2 * ∑ i, (-1:ℝ)^i.val * (1-Real.exp (-(a i*t))) * Zclock (a ∘ i.succAbove) ∧
    Zclock (Fin.cons s a) = (-1:ℝ)^(n+1) * Zclock a +
      2 * ∑ i, (-1:ℝ)^i.val * (a i/(s+a i)) * Zclock (a ∘ i.succAbove) ∧
    (Function.Injective a →
      Zclock a = ∏ i, ∏ j ∈ Finset.Ioi i, (a j - a i)/(a j + a i)) := by
  exact ⟨Zparity_formula a ha t ht, Zclock_rec a ha s hs,
    fun hd => (Zclock_eq_product a ha hd).trans (clock_product_formula a)⟩

theorem clock_deletion_empty (a : Fin 0 → ℝ) (t s : ℝ) (hs : 0 < s) :
    Zparity a t = 1 ∧ Zclock (Fin.cons s a) = 1 ∧ Zclock a = 1 := by
  have ha : ∀ i, 0 < a i := fun i => Fin.elim0 i
  let := expVector_prob a ha
  have hdr : Function.Injective (Fin.cons s a : Fin 1 → ℝ) := by intro i j _; omega
  have hpos : ∀ i, 0 < (Fin.cons s a : Fin 1 → ℝ) i := by
    intro i
    fin_cases i
    exact hs
  rw [Zclock_eq_product _ hpos hdr, clock_product_formula]
  simp [Zparity,Zclock,orientation_nil]

/-- The final expectation identity in Lemma 2.5, with no restriction on t. -/
theorem ordered_parity_ratio {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (hd : Function.Injective a) (t : ℝ) :
    (∫ x in chamber n, (∏ j, Real.sign (t - x j)) *
      (chamberDet a x / chamberProduct a) ∂orthant n) = Zparity a t / Zclock a := by
  have hn : dimSign n ≠ 0 := by intro h; simpa [h] using dimSign_sq n
  simp only [← orient_eq_sign, ← mul_div_assoc]
  rw [integral_div, chamber_parity a ha t, chamberProduct_clock a ha hd,
    mul_div_mul_left _ _ hn]

/-- Lemma 2.7. The type of pole slots repeats each rate with its prescribed
multiplicity. The strict comparison is with the actual waiting-time law. -/
theorem mode_dominance_lemma {d : ℕ} (k : Fin (d+1) → ℕ)
    (a : Fin (d+1) → ℝ) (ha : ∀ i, 0 < a i) (T : ℝ) (hT : 0 < T) :
    modeCDF k a T = (∫ x, (if sumLaw x < T then
      cascade _ (poleRate k a) (T-sumLaw x) else 0) ∂expVector a) ∧
    (k ≠ 0 → |modeCDF k a T| < modeCDF 0 a T) ∧
    modeCDF 0 a T = (expVector a).real {x | sumLaw x < T} ∧
    0 < modeCDF 0 a T ∧ modeCDF 0 a T < 1 := by
  refine ⟨actual_mode_representation k a ha T hT,?_,vacuumMass_prob a ha T hT,
    vacuumMass_pos_lt_one a ha T hT⟩
  intro hk
  have hpos : ∃ i, 0 < k i := by
    by_contra! h
    exact hk (funext fun i => Nat.eq_zero_of_le_zero (h i))
  exact strict_excited_cdf k hpos a ha T hT

/-- Lemma 2.8. The diagonal map has the claimed coefficients and norm
bound. An operator has the physical pairing if and only if it is J* M J. -/
theorem ellipsoid_compression_lemma {d : ℕ}
    (a : Fin (d+1) → ℝ) (ha : ∀ i, 0 < a i) (T : ℝ) (hT : 0 < T) :
    ∃ M : CoeffH (Fin (d+1) → ℕ) →L[ℂ] CoeffH (Fin (d+1) → ℕ),
      (∀ x k, M x k = (modeCDF k a T : ℂ) * x k) ∧
      ‖M‖ ≤ modeCDF 0 a T ∧ modeCDF 0 a T < 1 ∧
      ∀ A : PhysicalH (d+1) →L[ℂ] PhysicalH (d+1),
        (∀ F G, (∫ x in phaseCut (fun i => (a i)⁻¹) T,
          wignerPhase F G x ∂phaseVolume (d+1)) = ⟪G,A F⟫) ↔
          A = (ContinuousLinearMap.adjoint (bargmann (d+1)).toContinuousLinearMap).comp
            (M.comp (bargmann (d+1)).toContinuousLinearMap) := by
  let M := diagOperator (modesAt a T) (vacuumMass a T) (vacuum_nonneg a ha T hT)
    (fun k => mode_vacuum_dominates k a ha T hT)
  refine ⟨M, fun _ _ => rfl, diag_operator_bound _ _ _ _, (vacuumMass_pos_lt_one a ha T hT).2, ?_⟩
  intro A
  change _ ↔ A = ellipsoidDiag a ha T hT
  constructor
  · intro H
    apply ContinuousLinearMap.ext
    intro F
    apply ext_inner_left ℂ
    intro G
    exact (H F G).symm.trans (diagonal_physical_localization a ha T hT F G)
  · rintro rfl
    exact diagonal_physical_localization a ha T hT

#print axioms allpass_proposition
#print axioms clock_orientation_sign
#print axioms clock_deletion_lemma
#print axioms clock_deletion_empty
#print axioms ordered_parity_ratio
#print axioms mode_dominance_lemma
#print axioms ellipsoid_compression_lemma
end Flandrin
