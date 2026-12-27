module
public import OpposingRetainedPlateau

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin.OpposingGlobal
open scoped ContDiff

abbrev retainedQuadrant : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2}

def retainedAction (e R : ℝ) (hR : 1 ≤ R) (j : ℕ) (χ : ℝ → ℝ) :=
  tubeWeightedAction (globalShearFamily 4 e (inv_pos.mpr (zero_lt_one.trans_le hR))) e R⁻¹ R j χ

def retainedMasked (A : ℝ × ℝ → PhysOp 4) (m : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : PhysOp 4 :=
  (m p:ℂ) • A p

def retainedIntegral (A : ℝ × ℝ → PhysOp 4) (m : ℝ × ℝ → ℝ) : PhysOp 4 :=
  ∫ p in retainedQuadrant, retainedMasked A m p

theorem retained_integrable_mask {A : ℝ × ℝ → PhysOp 4} (hA : Integrable A volume)
    {m : ℝ × ℝ → ℝ} (hm : Measurable m) (hb : ∀ p, m p ∈ Icc (0:ℝ) 1) :
    Integrable (retainedMasked A m) volume := by
  refine hA.norm.mono' ((Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable.smul
    hA.aestronglyMeasurable) ?_
  filter_upwards with p
  rw [retainedMasked,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hb p).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (hb p).2

theorem retained_integral_sum {A : ℝ × ℝ → PhysOp 4} (I : Finset ℕ)
    {m : ℕ → ℝ × ℝ → ℝ} (hi : ∀ i ∈ I, Integrable (retainedMasked A (m i)) volume) :
    retainedIntegral A (fun p => ∑ i ∈ I, m i p) = ∑ i ∈ I, retainedIntegral A (m i) := by
  have he (p : ℝ × ℝ) : retainedMasked A (fun p => ∑ i ∈ I, m i p) p =
      ∑ i ∈ I, retainedMasked A (m i) p := by
    simp only [retainedMasked,Complex.ofReal_sum]
    clear hi
    induction I using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact zero_smul ℂ (A p)
    | @insert i I hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,← ih]
      exact add_smul (m i p:ℂ) (∑ j ∈ I, (m j p:ℂ)) (A p)
  unfold retainedIntegral
  simp_rw [he]
  exact integral_finsetSum _ (fun i hi' => (hi i hi').integrableOn)

theorem retained_integral_add {A : ℝ × ℝ → PhysOp 4} {m m' : ℝ × ℝ → ℝ}
    (hi : Integrable (retainedMasked A m) volume)
    (hi' : Integrable (retainedMasked A m') volume) :
    retainedIntegral A (fun p => m p + m' p) = retainedIntegral A m + retainedIntegral A m' := by
  have he (p : ℝ × ℝ) : retainedMasked A (fun p => m p + m' p) p =
      retainedMasked A m p + retainedMasked A m' p := by
    simp only [retainedMasked,Complex.ofReal_add]
    exact add_smul (m p:ℂ) (m' p:ℂ) (A p)
  unfold retainedIntegral
  simp_rw [he]
  exact integral_add hi.integrableOn hi'.integrableOn

theorem retained_window_integral {A : ℝ × ℝ → PhysOp 4} (hA : Integrable A volume)
    {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1/2) (e L R : ℝ) (N K : ℕ) :
    retainedIntegral A (retainedWindow e L R l N K) =
      retainedIntegral A (retainedLow R l) + retainedIntegral A (retainedNear e L R l N) +
        retainedIntegral A (retainedFar e L R l N K) := by
  obtain ⟨hm₀,hm₁,hm₂,_⟩ := retained_window_measurable e L R l N K
  have h := retained_window_range hl hl' e L R N K
  have h₀ := retained_integrable_mask hA hm₀ (fun p => (h p).1)
  have h₁ := retained_integrable_mask hA hm₁ (fun p => (h p).2.1)
  have h₂ := retained_integrable_mask hA hm₂ (fun p => (h p).2.2.1)
  have ht : Integrable (retainedMasked A (fun p =>
      retainedLow R l p + retainedNear e L R l N p)) volume := by
    refine (h₀.add h₁).congr ?_
    filter_upwards with p
    simp only [retainedMasked,Complex.ofReal_add,Pi.add_apply]
    exact (add_smul _ _ _).symm
  exact (retained_integral_add ht h₂).trans (congrArg (· + _) (retained_integral_add h₀ h₁))

#print axioms retained_integrable_mask
#print axioms retained_integral_sum
#print axioms retained_integral_add
#print axioms retained_window_integral
end Wigner.Opposing.Tube
