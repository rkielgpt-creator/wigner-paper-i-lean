module
public import AngularDecaySchur
public import WignerRateIntegratedRelative

@[expose] public section

/-!
Paper I p. 31, actual shifted diagonal.
The same Hermite expansion, real high block and geometric Schur row as
AngularDecayBlocks, but the weight is d_n+exp(-g/h) and its full
quadratic form is quadratureTail+exp(-g/h)*‖f‖², via Parseval.
-/

noncomputable section
namespace Wigner.Strip.Interior
open Set MeasureTheory Real Filter Topology Wigner.Fock
open scoped ComplexConjugate

variable {h R g B q c M : ℝ} {p : ℕ → Prop}

private lemma rate_filtered_square (s : Finset ℕ) (P : ℕ → Prop) [DecidablePred P]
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

private def ratePartialWave (hh : 0 < h) (f : WaveSpace) (s : Finset ℕ) : WaveSpace :=
  ∑ n ∈ s, inner ℂ (hermiteLp hh n) f • hermiteLp hh n

/-- Exact form of the diagonal d_n+exp(-g/h), not a substitute operator. -/
def rateQuadrature (hh : 0 < h) (g R : ℝ) (f : WaveSpace) : ℝ :=
  quadratureTail hh R f + exp (-g/h) * ‖f‖^2

theorem rate_quadrature_diagonal (hh : 0 < h) (g R : ℝ) (f : WaveSpace) :
    HasSum (fun n => ‖inner ℂ (hermiteLp hh n) f‖^2 * rateTail h g R n)
      (rateQuadrature hh g R f) := by
  have hs := (quadrature_diagonal hh R f).add
    ((hermite_parseval hh f).mul_right (exp (-g/h)))
  convert hs using 1
  · funext n
    unfold rateTail
    ring
  · unfold rateQuadrature
    ring

private def rateWeightedAmplitude (hh : 0 < h) (g R : ℝ) (f : WaveSpace) (n : ℕ) : ℝ :=
  ‖inner ℂ (hermiteLp hh n) f‖ * √(rateTail h g R n)

private lemma rate_partial_mass (hh : 0 < h) (g R : ℝ) (f : WaveSpace) (s : Finset ℕ) :
    (∑ n ∈ s, ‖inner ℂ (hermiteLp hh n) f‖^2 * rateTail h g R n) ≤
      rateQuadrature hh g R f :=
  sum_le_hasSum _ (fun n _ => mul_nonneg (sq_nonneg _) (rateTail_nonneg h g R n))
    (rate_quadrature_diagonal hh g R f)

private lemma rate_partial_weight (hh : 0 < h) (g R : ℝ) (f : WaveSpace) (s : Finset ℕ) :
    (∑ n ∈ s, rateWeightedAmplitude hh g R f n ^ 2) ≤ rateQuadrature hh g R f := by
  simp only [rateWeightedAmplitude,mul_pow,Real.sq_sqrt (rateTail_nonneg _ _ _ _)]
  exact rate_partial_mass hh g R f s

private def rateFormEntry (hh : 0 < h) (G : WaveSpace →L[ℂ] WaveSpace) (f : WaveSpace)
    (m n : ℕ) : ℂ :=
  conj (inner ℂ (hermiteLp hh m) f) *
    (inner ℂ (hermiteLp hh n) f * inner ℂ (hermiteLp hh m) (G (hermiteLp hh n)))

private lemma rate_partial_entries (hh : 0 < h) (G : WaveSpace →L[ℂ] WaveSpace)
    (f : WaveSpace) (s : Finset ℕ) :
    inner ℂ (ratePartialWave hh f s) (G (ratePartialWave hh f s)) =
      ∑ m ∈ s, ∑ n ∈ s, rateFormEntry hh G f m n := by
  unfold ratePartialWave
  rw [sum_inner, map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [inner_sum]
  simp only [map_smul, inner_smul_left, inner_smul_right, rateFormEntry, mul_left_comm]

private theorem rate_low_matrix [DecidablePred p] (hh : 0 < h) (G : WaveSpace →L[ℂ] WaveSpace)
    (hB : 0 ≤ B) (hq : 0 ≤ q) (h₁ : q < 1)
    (hE : ∀ m n, ¬(p m ∧ p n) →
      ‖inner ℂ (hermiteLp hh m) (G (hermiteLp hh n))‖ ≤
        B * q ^ ((n : ℤ) - m).natAbs * √(rateTail h g R n * rateTail h g R m))
    (f : WaveSpace) (s : Finset ℕ) :
    ‖inner ℂ (ratePartialWave hh f s) (G (ratePartialWave hh f s)) -
      inner ℂ (ratePartialWave hh f (s.filter p)) (G (ratePartialWave hh f (s.filter p)))‖ ≤
      B * (2 * (1 - q)⁻¹ * rateQuadrature hh g R f) := by
  let E (m n : ℕ) := if p m ∧ p n then (0 : ℂ) else rateFormEntry hh G f m n
  have he (m n : ℕ) : ‖E m n‖ ≤ B * (q ^ ((n : ℤ) - m).natAbs *
      (rateWeightedAmplitude hh g R f m * rateWeightedAmplitude hh g R f n)) := by
    unfold E rateWeightedAmplitude
    split_ifs with hp
    · rw [norm_zero]
      positivity
    · rw [rateFormEntry, norm_mul, Complex.norm_conj, norm_mul]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hE m n hp)
        (norm_nonneg _)) (norm_nonneg _)).trans_eq ?_
      rw [Real.sqrt_mul (rateTail_nonneg h g R n)]
      ring
  rw [rate_partial_entries, rate_partial_entries, rate_filtered_square]
  refine (schur_sum hB hq h₁ s _ E he).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (rate_partial_weight hh g R f s)
    (by have := sub_pos.mpr h₁; positivity)) hB

private theorem rate_high_matrix (hh : 0 < h) (G : WaveSpace →L[ℂ] WaveSpace)
    (hc : 0 < c) (hM : ‖G‖ ≤ M) (f : WaveSpace) (s : Finset ℕ)
    (hs : ∀ n ∈ s, c ≤ rateTail h g R n) :
    ‖inner ℂ (ratePartialWave hh f s) (G (ratePartialWave hh f s))‖ ≤
      M / c * rateQuadrature hh g R f := by
  have hm : 0 ≤ M := (norm_nonneg _).trans hM
  have hnorm : ‖ratePartialWave hh f s‖ ^ 2 = ∑ n ∈ s, ‖inner ℂ (hermiteLp hh n) f‖ ^ 2 :=
    (hermiteLp_orthonormal hh).orthogonalFamily.norm_sum
      (fun n => inner ℂ (hermiteLp hh n) f) s
  have ht : c * ‖ratePartialWave hh f s‖ ^ 2 ≤ rateQuadrature hh g R f := by
    rw [hnorm, mul_comm, Finset.sum_mul]
    exact le_trans (Finset.sum_le_sum (fun n hn => mul_le_mul_of_nonneg_left
      (hs n hn) (sq_nonneg _))) (rate_partial_mass hh g R f s)
  let u := ratePartialWave hh f s
  calc
    ‖inner ℂ u (G u)‖ ≤ ‖u‖ * (M * ‖u‖) :=
      (norm_inner_le_norm u (G u)).trans (mul_le_mul_of_nonneg_left
        ((G.le_opNorm u).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _))) (norm_nonneg _))
    _ = M / c * (c * ‖u‖ ^ 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (by positivity)

/-- Pass from all finite compressions to the full L² form via the true
unconditional Hermite expansion. The predicate p selects the high indices. -/
theorem rate_hermite_blocks_relative (hh : 0 < h) (G : WaveSpace →L[ℂ] WaveSpace)
    (hB : 0 ≤ B) (hq : 0 ≤ q) (h₁ : q < 1) (hc : 0 < c) (hM : ‖G‖ ≤ M)
    (hhigher : ∀ n, p n → c ≤ rateTail h g R n)
    (hE : ∀ m n, ¬(p m ∧ p n) →
      ‖inner ℂ (hermiteLp hh m) (G (hermiteLp hh n))‖ ≤
        B * q ^ ((n : ℤ) - m).natAbs * √(rateTail h g R n * rateTail h g R m))
    (f : WaveSpace) :
    ‖inner ℂ f (G f)‖ ≤ (B * (2 * (1 - q)⁻¹) + M / c) * rateQuadrature hh g R f := by
  classical
  have ht : Tendsto (ratePartialWave hh f) atTop (𝓝 f) := hermite_expansion hh f
  apply le_of_tendsto (ht.inner (𝕜 := ℂ) ((G.continuous.tendsto f).comp ht)).norm
  filter_upwards with s
  have hlow := rate_low_matrix hh G hB hq h₁ hE f s
  have hhigh := rate_high_matrix hh G hc hM f (s.filter p)
    (R := R) (fun n hn => hhigher n (Finset.mem_filter.mp hn).2)
  rw [add_mul, mul_assoc B]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add hlow hhigh)

#print axioms rate_quadrature_diagonal
#print axioms rate_hermite_blocks_relative

end Wigner.Strip.Interior
