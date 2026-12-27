module
public import FixedSigns

@[expose] public section
noncomputable section
namespace Flandrin.FixedCount.Dirichlet
open MeasureTheory Real Filter Topology

variable {X ι : Type*} [MeasurableSpace X] [Fintype ι] [DecidableEq ι]
    {μ : Measure X} {W : X → ℂ} {v : ι → X → ℝ}

def signs (v : ι → X → ℝ) (x : X) : ι → Bool := fun i => decide (0 < v i x)

omit [DecidableEq ι] [Fintype ι] in
theorem measurable_signs (hv : ∀ i, Measurable (v i)) : Measurable (signs v) := by
  apply Measurable.of_eval
  intro i
  have h : MeasurableSet {x | 0 < v i x} := measurableSet_lt measurable_const (hv i)
  have e : (fun x => signs v x i) = (fun x => if 0 < v i x then true else false) := by
    funext x
    by_cases hx : 0 < v i x <;> simp [signs,hx]
  rw [e]
  exact
    (Measurable.ite h (measurable_const (a:=true)) (measurable_const (a:=false)))

omit [MeasurableSpace X] [DecidableEq ι] in
theorem pattern_norm (v : ι → X → ℝ) (b : ι → Bool) (ε U : ℝ) (x : X) :
    ‖pattern v b ε U x‖ ≤ 6 ^ Fintype.card ι := by
  have h (i : ι) : ‖side (b i) ε U (v i x)‖ ≤ 6 := by
    unfold side
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,dir_norm,one_mul,norm_div,norm_one,Complex.norm_ofNat]
    linarith [cent_bound ε U (v i x)]
  rw [pattern,norm_prod]
  simpa using Finset.prod_le_prod₀ (s:=Finset.univ) (f:=fun i => ‖side (b i) ε U (v i x)‖)
    (g:=fun _ => (6:ℝ)) (fun _ _ => norm_nonneg _) (fun i _ => h i)

theorem pattern_integral_bound (hv : ∀ i, Measurable (v i)) (hw : Integrable W μ)
    (hn : ∀ᵐ x ∂μ, ∀ i, v i x ≠ 0)
    {B : ℝ} (b : ι → Bool)
    (h : ∀ ε U, 0 < ε → ε < U → ∀ s, ‖∫ x, term v ε U s x * W x ∂μ‖ ≤ B) :
    ‖∫ x, (if b = signs v x then W x else 0) ∂μ‖ ≤ 2^Fintype.card ι * B := by
  let U (n : ℕ) := (n:ℝ)+2
  let ε (n : ℕ) := (U n)⁻¹
  have hu : Tendsto U atTop atTop := tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  have he : Tendsto ε atTop (𝓝 0) := hu.inv_tendsto_atTop
  let F (n : ℕ) (x : X) := pattern v b (ε n) (U n) x * W x
  have hh : Tendsto (fun n => ∫ x, F n x ∂μ) atTop
      (𝓝 (∫ x, (if b = signs v x then W x else 0) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => 6^Fintype.card ι * ‖W x‖)
    · intro n
      have hm : Measurable (pattern v b (ε n) (U n)) := by
        unfold pattern side
        exact Finset.measurable_fun_prod _ (fun i _ => (measurable_const.mul
          ((cent_cont _ _).measurable.comp (hv i))).add measurable_const)
      exact hm.aestronglyMeasurable.mul hw.aestronglyMeasurable
    · exact hw.norm.const_mul _
    · intro n
      filter_upwards with x
      unfold F
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (pattern_norm _ _ _ _ _) (norm_nonneg _)
    · filter_upwards [hn] with x hx
      have ht : Tendsto (fun n => pattern v b (ε n) (U n) x) atTop
          (𝓝 (if b = signs v x then 1 else 0)) := pattern_limit he hu b hx
      simpa only [F,ite_mul,one_mul,zero_mul] using ht.mul_const (W x)
  apply le_of_tendsto hh.norm
  filter_upwards with n
  have hu' : 1 < U n := by unfold U; linarith [Nat.cast_nonneg (α:=ℝ) n]
  exact pattern_bound hv hw b (h (ε n) (U n) (inv_pos.mpr (zero_lt_one.trans hu'))
    ((inv_lt_one_of_one_lt₀ hu').trans hu'))

#print axioms pattern_integral_bound

theorem boolean_integral_bound (hv : ∀ i, Measurable (v i)) (hw : Integrable W μ)
    (hn : ∀ᵐ x ∂μ, ∀ i, v i x ≠ 0)
    {B : ℝ} (hB : 0 ≤ B) (φ : (ι → Bool) → Prop)
    (h : ∀ ε U, 0 < ε → ε < U → ∀ s, ‖∫ x, term v ε U s x * W x ∂μ‖ ≤ B) :
    ‖∫ x in {x | φ (signs v x)}, W x ∂μ‖ ≤ 4^Fintype.card ι * B := by
  classical
  let A := Finset.univ.filter φ
  let F (b : ι → Bool) (x : X) := if b = signs v x then W x else 0
  have E : MeasurableSet {x | φ (signs v x)} :=
    (Set.toFinite {b | φ b}).measurableSet.preimage (measurable_signs hv)
  have he : {x | φ (signs v x)}.indicator W = fun x => ∑ b ∈ A, F b x := by
    funext x
    simp [F,Finset.sum_ite_eq',A,Set.indicator]
  have hi (b : ι → Bool) : Integrable (F b) μ := by
    have hm : MeasurableSet {x | b = signs v x} :=
      measurableSet_eq_fun measurable_const (measurable_signs hv)
    refine (hw.indicator hm).congr (ae_of_all _ fun x => ?_)
    simp [F,Set.indicator]
  rw [← integral_indicator E,he,integral_finsetSum _ (fun b _ => hi b)]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (s:=A) (fun b _ => pattern_integral_bound hv hw hn b h)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  have hA : (A.card : ℝ) ≤ 2^Fintype.card ι := by
    have hc := Finset.card_le_univ A
    rw [Fintype.card_fun,Fintype.card_bool] at hc
    exact_mod_cast hc
  refine (mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ 2^Fintype.card ι * B)).trans_eq ?_
  rw [← mul_assoc,← mul_pow]
  norm_num

#print axioms boolean_integral_bound
end Flandrin.FixedCount.Dirichlet
