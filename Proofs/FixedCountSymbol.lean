module
public import FixedCountCombined

@[expose] public section

/-! Fubini for the full physical pairing and independent truncations.
No scalar multiplier estimate is used in the symbol identity. -/

noncomputable section
namespace Flandrin.FixedCount
open Complex MeasureTheory Filter Matrix Oscillator Set
open scoped ComplexInnerProductSpace Matrix ComplexConjugate

def truncatedFactor (ε M s : ℝ) : ℂ :=
  ∫ t : ℝ in {t : ℝ | ε ≤ |t| ∧ |t| ≤ M}, exp (↑(s*t) * I) / ↑t

namespace FlatData
variable {ι : Type*} [Fintype ι] {d n : ℕ} (D : FlatData ι n) (a : Fin d → ι → ℝ)
    (θ ε M : ι → ℝ)

theorem pvWeight_integrable (he : ∀ i, 0 < ε i) : Integrable (pvWeight θ ε M) volume := by
  let b : Fin 0 → ι → ℝ := Fin.elim0
  have eq : pvWeight θ ε M = kernel (fun _ => 0) b 0 θ ε M := by
    funext t
    by_cases ht : t ∈ cut ε M <;> simp [pvWeight,kernel,ht,core]
  rw [eq]
  exact kernel_integrable continuous_const _ _ _ _ _ he

omit [Fintype ι] in
theorem normalPolynomial_measurable (i : ι) : Measurable (D.normalPolynomial a i) := by
  let P := fun y : PhaseX d × Pair n =>
    quadraticWindow (fun j => a j i) y.1 +
      (y.2.1 ⬝ᵥ (D.B i *ᵥ y.2.1) + D.b i ⬝ᵥ y.2.1 + D.c i - D.v i ⬝ᵥ y.2.2)
  have hm : Measurable P := by
    unfold P quadraticWindow Matrix.mulVec dotProduct
    fun_prop
  exact hm.comp (splitPhase d n).measurable

theorem normalPhase_joint :
    Measurable (fun y : (ι → ℝ) × PhaseX (d+n) => D.normalPhase a y.1 y.2) := by
  simp_rw [normalPhase_sum]
  exact Finset.measurable_fun_sum _ fun i _ =>
    ((measurable_pi_apply i).comp measurable_fst).mul
      ((D.normalPolynomial_measurable a i).comp measurable_snd)

/-- The truncated integral becomes the product of the actual one-variable
Dirichlet factors at the polynomial values, with the prescribed shifts. -/
theorem physical_symbol (x : PhaseX (d+n)) :
    (∫ t, pvWeight θ ε M t * exp (↑(D.normalPhase a t x)*I)) =
      ∏ i, truncatedFactor (ε i) (M i) (θ i + D.normalPolynomial a i x) := by
  let S := fun i => {t : ℝ | ε i ≤ |t| ∧ |t| ≤ M i}
  let F := fun i (t : ℝ) =>
    S i |>.indicator (fun s => exp (↑((θ i + D.normalPolynomial a i x)*s)*I) / ↑s) t
  have hS (i) : MeasurableSet (S i) :=
    (isClosed_le continuous_const continuous_abs).measurableSet.inter
      (isClosed_le continuous_abs continuous_const).measurableSet
  have he (i) : truncatedFactor (ε i) (M i) (θ i + D.normalPolynomial a i x) =
      ∫ t : ℝ, F i t := (integral_indicator (hS i)).symm
  simp_rw [he]
  rw [← integral_fintype_prod_volume_eq_prod F]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ cut ε M
  · have hF (i) : F i (t i) =
        exp (↑((θ i + D.normalPolynomial a i x)*t i)*I) / ↑(t i) :=
      indicator_of_mem (show t i ∈ S i from ht i) _
    simp_rw [hF]
    rw [pvWeight, indicator_of_mem ht,div_mul_eq_mul_div,← exp_add,
      Finset.prod_div_distrib,← exp_sum,← ofReal_prod, ← add_mul,
      ← ofReal_add, ← Finset.sum_mul, ← ofReal_sum]
    rw [normalPhase_sum,dotProduct,← Finset.sum_add_distrib]
    congr 4
    exact Finset.sum_congr rfl fun i _ => by ring
  · have hn : ∃ i, t i ∉ S i := not_forall.mp ht
    obtain ⟨i,hi⟩ := hn
    rw [pvWeight,indicator_of_notMem ht,zero_mul]
    exact (Finset.prod_eq_zero (Finset.mem_univ i)
      (show F i (t i) = 0 from indicator_of_notMem hi _)).symm

/-- Fubini holds for every physical L² pair with integrable Wigner function. -/
theorem physical_fubini (he : ∀ i, 0 < ε i) (F G : PhysicalH (d+n))
    (hw : Integrable (wignerPhase F G) (phaseVolume (d+n))) :
    (∫ t, pvWeight θ ε M t * D.physicalPair a F G t) =
    ∫ x, (∏ i, truncatedFactor (ε i) (M i) (θ i + D.normalPolynomial a i x)) *
      wignerPhase F G x ∂phaseVolume (d+n) := by
  let _ : SFinite (phaseVolume (d+n)) := by unfold phaseVolume; infer_instance
  let J := fun t x => pvWeight θ ε M t *
    (exp (↑(D.normalPhase a t x)*I) * wignerPhase F G x)
  let Z := fun y : (ι → ℝ) × PhaseX (d+n) => exp (↑(D.normalPhase a y.1 y.2)*I)
  have hm : Measurable Z := by
    exact (Complex.continuous_ofReal.measurable.comp (D.normalPhase_joint a)).mul
      measurable_const |>.cexp
  have hi : Integrable (Function.uncurry J) (volume.prod (phaseVolume (d+n))) := by
    refine (((pvWeight_integrable θ ε M he).mul_prod hw).bdd_mul
      (c := 1) hm.aestronglyMeasurable ?_).congr ?_
    · exact Eventually.of_forall fun y => (norm_exp_ofReal_mul_I _).le
    · exact Eventually.of_forall fun y => mul_left_comm _ _ _
  unfold physicalPair
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap (f := J) hi]
  apply integral_congr_ae
  filter_upwards with x
  rw [← D.physical_symbol a θ ε M x,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with t
  exact (mul_assoc _ _ _).symm

end FlatData

variable {α β : Type*} [Fintype α] [Fintype β] {d n : ℕ}

def packetBlocks (z : α → Fin d → ℂ) (f : α → FlatSpace n) : PhysicalH (d+n) :=
  ∑ i, blockLp (packetLp (z i)) (f i)

theorem packetBlocks_integrable
    (z : α → Fin d → ℂ) (w : β → Fin d → ℂ) (f : α → FlatSpace n) (g : β → FlatSpace n)
    (hw : ∀ i j, Integrable (fun y : Pair n => wignerN (f i) (g j) y.1 y.2) volume) :
    Integrable (wignerPhase (packetBlocks z f) (packetBlocks w g)) (phaseVolume (d+n)) := by
  let H (i : α) (j : β) := wignerPhase
    (blockLp (packetLp (z i)) (f i)) (blockLp (packetLp (w j)) (g j))
  have hi (i : α) (j : β) : Integrable (H i j) (phaseVolume (d+n)) :=
    wignerPhase_blocks_integrable _ _ _ _ (wigner_packet_integrable _ _) (hw i j)
  refine (integrable_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ
    (fun j _ => hi i j))).congr ?_
  exact Eventually.of_forall fun x => (wignerPhase_finite _ _ x).symm

namespace FlatData
variable {ι : Type*} [Fintype ι] (D : FlatData ι n) (a : Fin d → ι → ℝ)
    (θ ε M : ι → ℝ)

/-- The truncated symbol on finite packets, conditional on the scalar
multiplier bound. All dimensions, radii and shifts remain free. -/
theorem packet_symbol_bound
    {B : ℝ} (hB : 0 ≤ B) (h : ScalarEstimate ι (Fin d) B)
    (ha : ∀ j i, 0 ≤ a j i) (he : ∀ i, 0 < ε i) (hM : ∀ i, ε i < M i)
    (z : α → Fin d → ℂ) (w : β → Fin d → ℂ) (f : α → FlatSpace n) (g : β → FlatSpace n)
    (hw : ∀ i j, Integrable (fun y : Pair n => wignerN (f i) (g j) y.1 y.2) volume) :
    ‖∫ x, (∏ i, truncatedFactor (ε i) (M i) (θ i + D.normalPolynomial a i x)) *
      wignerPhase (packetBlocks z f) (packetBlocks w g) x ∂phaseVolume (d+n)‖ ≤
      B * ‖packetBlocks z f‖ * ‖packetBlocks w g‖ := by
  rw [← D.physical_fubini a θ ε M he _ _ (packetBlocks_integrable z w f g hw)]
  exact D.physical_packet_truncation_bound a θ ε M hB h ha he hM z w f g hw

#print axioms physical_symbol
#print axioms physical_fubini
#print axioms packet_symbol_bound
end FlatData
#print axioms packetBlocks_integrable
end Flandrin.FixedCount
