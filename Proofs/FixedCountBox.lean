module
public import FixedCountSlice

@[expose] public section

/-! # The large-column case of the box estimate

A central interval of length 2 exp(−h/2) and the bound exp(−h/2) on
its complement give a dimension-independent constant of three.
-/
noncomputable section
namespace Flandrin.FixedCount.Oscillator
open MeasureTheory Filter
open scoped Matrix

theorem interval_split {f : ℝ → ℂ} {l u δ : ℝ} (z : ℝ) (hδ : 0 ≤ δ)
    (hl : u-l ≤ 1) (hf : ∀ x ∈ Set.Icc l u, ‖f x‖ ≤ 1)
    (hs : ∀ x ∈ Set.Icc l u, δ ≤ |x-z| → ‖f x‖ ≤ δ) :
    ‖∫ x in Set.Icc l u, f x‖ ≤ 3 * δ := by
  let s := Set.Icc (z-δ) (z+δ)
  let g := s.indicator (fun _ => (1:ℝ))
  have hm : MeasurableSet s := measurableSet_Icc
  have hi : IntegrableOn g (Set.Icc l u) := by
    exact ((integrableOn_const isCompact_Icc.measure_lt_top.ne).integrable_indicator hm).integrableOn
  have hc : IntegrableOn (fun _ => δ) (Set.Icc l u) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  have h₀ : ∀ᵐ x ∂volume.restrict (Set.Icc l u), ‖f x‖ ≤ g x + δ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    by_cases hz : x ∈ s
    · rw [show g x = 1 from Set.indicator_of_mem hz _]
      exact (hf x hx).trans (le_add_of_nonneg_right hδ)
    · rw [show g x = 0 from Set.indicator_of_notMem hz _, zero_add]
      exact hs x hx (le_of_not_ge fun he => hz (by
        unfold s;rw [Set.mem_Icc];constructor <;> linarith [(abs_le.mp he).1,(abs_le.mp he).2]))
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (hi.add hc)
    h₀).trans ?_
  rw [show (g + fun _ => δ) = (fun x => g x + δ) from rfl, integral_add hi hc,
    setIntegral_const, smul_eq_mul]
  unfold g
  rw [setIntegral_indicator hm,setIntegral_const,smul_eq_mul,mul_one]
  have ht : volume.real (Set.Icc l u ∩ s) ≤ 2*δ := by
    refine (measureReal_mono Set.inter_subset_right (isCompact_Icc.measure_lt_top.ne)).trans ?_
    rw [Real.volume_real_Icc]
    exact max_le (by linarith) (by positivity)
  have hl' : volume.real (Set.Icc l u) ≤ 1 := by
    rw [Real.volume_real_Icc];exact max_le hl zero_le_one
  nlinarith only [ht,mul_le_mul_of_nonneg_right hl' hδ]

variable {ρ : Type*} [Fintype ρ] {m : ℕ}

theorem box_large_column {P : Vec (m+1) → ℝ} (hp : Continuous P)
    (a : ρ → Vec (m+1)) (E : ρ → ℝ) (θ : Vec (m+1))
    {l u : Vec (m+1)} (hl : ∀ i, u i - l i ≤ 1)
    (hs : ∀ t ∈ Set.Icc l u, ∀ i, 1 ≤ |t i|)
    (j : Fin (m+1)) (h : ℝ) (hj : Real.exp (2*h) ≤ columnSq a j) :
    ‖∫ t in Set.Icc l u, scalar P a E θ t‖ ≤ 3 * Real.exp (-h/2) := by
  have hi : IntegrableOn (scalar P a E θ) (Set.Icc l u) :=
    (scalar_continuousOn hp a E θ fun t ht i =>
      abs_pos.mp (zero_lt_one.trans_le (hs t ht i))).integrableOn_compact isCompact_Icc
  apply sliced_bound j hi hl (by positivity)
  intro w hw
  have hx : ∀ x ∈ Set.Icc (l j) (u j), slice j x w ∈ Set.Icc l u :=
    fun _ hx => (slice_mem _ _ _ _ _).mpr ⟨hx,hw⟩
  refine interval_split (center a j (slice j 0 w)) (Real.exp_pos _).le (hl j)
    (fun x h' => scalar_le_one P a E θ _ (hs _ (hx _ h'))) ?_
  intro x h' hδ
  have hz : center a j (slice j x w) = center a j (slice j 0 w) := by
    rw [← slice_update j 0 x,center_shift]
  refine (scalar_norm_le P a E θ _ (hs _ (hx _ h'))).trans (Real.exp_le_exp.mpr ?_)
  have hlo := off_center a j (slice j x w) h hj (by rwa [slice_self, hz])
  linarith only [hlo]

#print axioms box_large_column
end Flandrin.FixedCount.Oscillator
