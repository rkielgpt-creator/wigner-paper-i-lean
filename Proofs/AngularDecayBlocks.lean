module
public import AngularDecaySchur

@[expose] public section

/-!
Split a finite matrix by deleting the square supported on the high
indices. Only the deleted square needs the operator norm. Finite
estimates use the full quadrature mass of the original wave.
-/

noncomputable section
namespace Wigner.Strip.Interior
open Set MeasureTheory Real Filter Topology Wigner.Fock
open scoped ComplexConjugate

variable {h R B q c M : ℝ} {p : ℕ → Prop}

private lemma filtered_square (s : Finset ℕ) (P : ℕ → Prop) [DecidablePred P]
    (E : ℕ → ℕ → ℂ) :
    (∑ m ∈ s, ∑ n ∈ s, E m n) -
      (∑ m ∈ s.filter P, ∑ n ∈ s.filter P, E m n) =
      ∑ m ∈ s, ∑ n ∈ s, if P m ∧ P n then 0 else E m n := by
  simp_rw [Finset.sum_filter]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m _
  by_cases hm : P m
  · simp only [hm, ite_true, true_and]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hn : P n <;> simp [hn]
  · simp [hm]

private def partialWave (hh : 0 < h) (f : WaveSpace) (s : Finset ℕ) : WaveSpace :=
  ∑ n ∈ s, inner ℂ (hermiteLp hh n) f • hermiteLp hh n

private def weightedAmplitude (hh : 0 < h) (R : ℝ) (f : WaveSpace) (n : ℕ) : ℝ :=
  ‖inner ℂ (hermiteLp hh n) f‖ * √(hermiteTail h n R)

private lemma mass_nonneg (h R : ℝ) (n : ℕ) : 0 ≤ hermiteTail h n R :=
  integral_nonneg (fun _ => sq_nonneg _)

private lemma partial_mass (hh : 0 < h) (R : ℝ) (f : WaveSpace) (s : Finset ℕ) :
    (∑ n ∈ s, ‖inner ℂ (hermiteLp hh n) f‖ ^ 2 * hermiteTail h n R) ≤
      quadratureTail hh R f :=
  sum_le_hasSum _ (fun n _ => mul_nonneg (sq_nonneg _) (mass_nonneg h R n))
    (quadrature_diagonal hh R f)

private lemma partial_weight (hh : 0 < h) (R : ℝ) (f : WaveSpace) (s : Finset ℕ) :
    (∑ n ∈ s, weightedAmplitude hh R f n ^ 2) ≤ quadratureTail hh R f := by
  simp only [weightedAmplitude, mul_pow, Real.sq_sqrt (mass_nonneg _ _ _)]
  exact partial_mass hh R f s

private def formEntry (hh : 0 < h) (G : WaveSpace →L[ℂ] WaveSpace) (f : WaveSpace)
    (m n : ℕ) : ℂ :=
  conj (inner ℂ (hermiteLp hh m) f) *
    (inner ℂ (hermiteLp hh n) f * inner ℂ (hermiteLp hh m) (G (hermiteLp hh n)))

private lemma partial_entries (hh : 0 < h) (G : WaveSpace →L[ℂ] WaveSpace)
    (f : WaveSpace) (s : Finset ℕ) :
    inner ℂ (partialWave hh f s) (G (partialWave hh f s)) =
      ∑ m ∈ s, ∑ n ∈ s, formEntry hh G f m n := by
  unfold partialWave
  rw [sum_inner, map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [inner_sum]
  simp only [map_smul, inner_smul_left, inner_smul_right, formEntry, mul_left_comm]

private theorem low_matrix [DecidablePred p] (hh : 0 < h) (G : WaveSpace →L[ℂ] WaveSpace)
    (hB : 0 ≤ B) (hq : 0 ≤ q) (h₁ : q < 1)
    (hE : ∀ m n, ¬(p m ∧ p n) →
      ‖inner ℂ (hermiteLp hh m) (G (hermiteLp hh n))‖ ≤
        B * q ^ ((n : ℤ) - m).natAbs * √(hermiteTail h n R * hermiteTail h m R))
    (f : WaveSpace) (s : Finset ℕ) :
    ‖inner ℂ (partialWave hh f s) (G (partialWave hh f s)) -
      inner ℂ (partialWave hh f (s.filter p)) (G (partialWave hh f (s.filter p)))‖ ≤
      B * (2 * (1 - q)⁻¹ * quadratureTail hh R f) := by
  let E (m n : ℕ) := if p m ∧ p n then (0 : ℂ) else formEntry hh G f m n
  have he (m n : ℕ) : ‖E m n‖ ≤ B * (q ^ ((n : ℤ) - m).natAbs *
      (weightedAmplitude hh R f m * weightedAmplitude hh R f n)) := by
    unfold E weightedAmplitude
    split_ifs with hp
    · rw [norm_zero]
      positivity
    · rw [formEntry, norm_mul, Complex.norm_conj, norm_mul]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hE m n hp)
        (norm_nonneg _)) (norm_nonneg _)).trans_eq ?_
      rw [Real.sqrt_mul (mass_nonneg h R n)]
      ring
  rw [partial_entries, partial_entries, filtered_square]
  refine (schur_sum hB hq h₁ s _ E he).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (partial_weight hh R f s)
    (by have := sub_pos.mpr h₁; positivity)) hB

private theorem high_matrix (hh : 0 < h) (G : WaveSpace →L[ℂ] WaveSpace)
    (hc : 0 < c) (hM : ‖G‖ ≤ M) (f : WaveSpace) (s : Finset ℕ)
    (hs : ∀ n ∈ s, c ≤ hermiteTail h n R) :
    ‖inner ℂ (partialWave hh f s) (G (partialWave hh f s))‖ ≤
      M / c * quadratureTail hh R f := by
  have hm : 0 ≤ M := (norm_nonneg _).trans hM
  have hnorm : ‖partialWave hh f s‖ ^ 2 = ∑ n ∈ s, ‖inner ℂ (hermiteLp hh n) f‖ ^ 2 :=
    (hermiteLp_orthonormal hh).orthogonalFamily.norm_sum
      (fun n => inner ℂ (hermiteLp hh n) f) s
  have ht : c * ‖partialWave hh f s‖ ^ 2 ≤ quadratureTail hh R f := by
    rw [hnorm, mul_comm, Finset.sum_mul]
    exact le_trans (Finset.sum_le_sum (fun n hn => mul_le_mul_of_nonneg_left
      (hs n hn) (sq_nonneg _))) (partial_mass hh R f s)
  let u := partialWave hh f s
  calc
    ‖inner ℂ u (G u)‖ ≤ ‖u‖ * (M * ‖u‖) :=
      (norm_inner_le_norm u (G u)).trans (mul_le_mul_of_nonneg_left
        ((G.le_opNorm u).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _))) (norm_nonneg _))
    _ = M / c * (c * ‖u‖ ^ 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (by positivity)

/-- Pass from all finite compressions to the full L² form via the true
unconditional Hermite expansion. The predicate p selects the high indices. -/
theorem hermite_blocks_relative (hh : 0 < h) (G : WaveSpace →L[ℂ] WaveSpace)
    (hB : 0 ≤ B) (hq : 0 ≤ q) (h₁ : q < 1) (hc : 0 < c) (hM : ‖G‖ ≤ M)
    (hhigher : ∀ n, p n → c ≤ hermiteTail h n R)
    (hE : ∀ m n, ¬(p m ∧ p n) →
      ‖inner ℂ (hermiteLp hh m) (G (hermiteLp hh n))‖ ≤
        B * q ^ ((n : ℤ) - m).natAbs * √(hermiteTail h n R * hermiteTail h m R))
    (f : WaveSpace) :
    ‖inner ℂ f (G f)‖ ≤ (B * (2 * (1 - q)⁻¹) + M / c) * quadratureTail hh R f := by
  classical
  have ht : Tendsto (partialWave hh f) atTop (𝓝 f) := hermite_expansion hh f
  apply le_of_tendsto (ht.inner (𝕜 := ℂ) ((G.continuous.tendsto f).comp ht)).norm
  filter_upwards with s
  have hlow := low_matrix hh G hB hq h₁ hE f s
  have hhigh := high_matrix hh G hc hM f (s.filter p)
    (R := R) (fun n hn => hhigher n (Finset.mem_filter.mp hn).2)
  rw [add_mul, mul_assoc B]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add hlow hhigh)

#print axioms hermite_blocks_relative

end Wigner.Strip.Interior
