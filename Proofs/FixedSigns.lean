module
public import FixedPVFactor

@[expose] public section
noncomputable section
namespace Flandrin.FixedCount.Dirichlet
open MeasureTheory Real Filter Topology

def centered (ε U s : ℝ) : ℂ := ↑(step ε U s) - 1/2
def dir (b : Bool) : ℂ := if b then 1 else -1
def side (b : Bool) (ε U s : ℝ) : ℂ := dir b * centered ε U s + 1/2

theorem cent_cont (ε U : ℝ) : Continuous (centered ε U) := by
  have h : Continuous integral :=
    intervalIntegral.continuous_primitive (fun a b => continuous_sinc.intervalIntegrable a b) 0
  unfold centered step
  fun_prop

theorem cent_bound (ε U s : ℝ) : ‖centered ε U s‖ ≤ 5 := by
  unfold centered
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_real,Real.norm_eq_abs,norm_div,norm_one,Complex.norm_ofNat]
  linarith [step_bound ε U s]

theorem dir_norm (b : Bool) : ‖dir b‖ = 1 := by cases b <;> simp [dir]

variable {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    {μ : Measure X} {W : X → ℂ} {v : ι → X → ℝ}

def term (v : ι → X → ℝ) (ε U : ℝ) (s : Finset ι) (x : X) :=
  ∏ i ∈ s, centered ε U (v i x)

def pattern (v : ι → X → ℝ) (b : ι → Bool) (ε U : ℝ) (x : X) :=
  ∏ i, side (b i) ε U (v i x)

omit [Fintype ι] in
theorem term_int (hv : ∀ i, Measurable (v i)) (hw : Integrable W μ) (ε U : ℝ)
    (s : Finset ι) : Integrable (fun x => term v ε U s x * W x) μ := by
  have hm : Measurable (term v ε U s) := by
    unfold term
    exact Finset.measurable_fun_prod _ (fun i _ => (cent_cont ε U).measurable.comp (hv i))
  refine hw.bdd_mul (c := (5:ℝ)^s.card) hm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [term,norm_prod]
  simpa using Finset.prod_le_prod₀ (s:=s) (f:=fun i => ‖centered ε U (v i x)‖)
    (g:=fun _ => (5:ℝ)) (fun _ _ => norm_nonneg _) (fun _ _ => cent_bound _ _ _)

variable [DecidableEq ι]

def coefficient (b : ι → Bool) (s : Finset ι) : ℂ :=
  (∏ i ∈ s, dir (b i)) * ∏ _i ∈ Finset.univ \ s, (1/2:ℂ)

theorem coeff_le (b : ι → Bool) (s : Finset ι) : ‖coefficient b s‖ ≤ 1 := by
  rw [coefficient,norm_mul,norm_prod,norm_prod]
  simp only [dir_norm,Finset.prod_const_one,one_mul]
  apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
  intro _ _
  rw [norm_div,norm_one,Complex.norm_ofNat]
  norm_num

omit [MeasurableSpace X] in
theorem pattern_expansion (v : ι → X → ℝ) (b : ι → Bool) (ε U : ℝ) (x : X) :
    pattern v b ε U x =
      ∑ s ∈ (Finset.univ : Finset ι).powerset, coefficient b s * term v ε U s x := by
  unfold pattern side
  rw [Finset.prod_add]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.prod_mul_distrib,coefficient,term]
  ring

theorem pattern_bound (hv : ∀ i, Measurable (v i)) (hw : Integrable W μ)
    {ε U B : ℝ} (b : ι → Bool)
    (h : ∀ s, ‖∫ x, term v ε U s x * W x ∂μ‖ ≤ B) :
    ‖∫ x, pattern v b ε U x * W x ∂μ‖ ≤ 2^Fintype.card ι * B := by
  simp_rw [pattern_expansion,Finset.sum_mul,mul_assoc]
  rw [integral_finsetSum _ (fun s _ => (term_int hv hw ε U s).const_mul (coefficient b s))]
  refine (norm_sum_le _ _).trans ?_
  have H (s : Finset ι) :
      ‖∫ x, coefficient b s * (term v ε U s x * W x) ∂μ‖ ≤ B := by
    rw [integral_const_mul,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (coeff_le b s)).trans (h s)
  simpa [Finset.card_powerset] using
    (Finset.sum_le_sum (s:=(Finset.univ : Finset ι).powerset) (fun s _ => H s))

theorem side_limit {ε U : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0)) (hu : Tendsto U atTop atTop)
    (b : Bool) {s : ℝ} (hs : s ≠ 0) :
    Tendsto (fun n => side b (ε n) (U n) s) atTop (𝓝 (if b = decide (0 < s) then 1 else 0)) := by
  have ht := Complex.continuous_ofReal.continuousAt.tendsto.comp (step_tendsto he hu hs)
  have H := ((ht.sub_const (1/2:ℂ)).const_mul (dir b)).add_const (1/2:ℂ)
  convert H using 2
  · rfl
  · cases b <;> by_cases h : 0 < s <;> norm_num [dir,h]

omit [MeasurableSpace X] in
theorem pattern_limit {ε U : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0)) (hu : Tendsto U atTop atTop)
    (b : ι → Bool) {x : X} (hx : ∀ i, v i x ≠ 0) :
    Tendsto (fun n => pattern v b (ε n) (U n) x) atTop
      (𝓝 (if b = (fun i => decide (0 < v i x)) then 1 else 0)) := by
  have h := tendsto_finsetProd (Finset.univ : Finset ι) (fun i _ => side_limit he hu (b i) (hx i))
  simp only [Finset.prod_boole,Finset.mem_univ,forall_true_left] at h
  simpa only [pattern,funext_iff] using h

#print axioms pattern_bound
#print axioms pattern_limit
end Flandrin.FixedCount.Dirichlet
