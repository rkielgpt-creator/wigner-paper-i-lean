module
public import FixedCountWeight

@[expose] public section

/-! # Summing short-interval bounds with an integrable error -/
noncomputable section
namespace Flandrin.FixedCount.Oscillation
open MeasureTheory Set Filter Oscillator

theorem partition {f : ℝ → ℂ} {g : ℝ → ℝ} {a b d C : ℝ}
    (hab : a ≤ b) (hf : IntegrableOn f (Icc a b)) (hg : IntegrableOn g (Icc a b))
    (hd : 0 < d) (hc : 0 ≤ C)
    (h : ∀ l u, a ≤ l → l ≤ u → u ≤ b → u-l ≤ d →
      ‖∫ x in l..u, f x‖ ≤ C + ∫ x in l..u, g x)
    (N : ℕ) (hN : b-a ≤ N*d) :
    ‖∫ x in Icc a b, f x‖ ≤ N*C + ∫ x in Icc a b, g x := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab]
  induction N generalizing a with
  | zero =>
    rw [Nat.cast_zero,zero_mul] at hN
    have he : a = b := by linarith
    simp [he]
  | succ N ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    by_cases h₀ : b-a ≤ d
    · exact (h a b le_rfl hab le_rfl h₀).trans
        (add_le_add_left (le_add_of_nonneg_left (by positivity)) _)
    have h₁ : a ≤ a+d := le_add_of_nonneg_right hd.le
    have h₂ : a+d ≤ b := by linarith
    have hp := ih h₂ (hf.mono_set (Icc_subset_Icc_left h₁))
      (hg.mono_set (Icc_subset_Icc_left h₁))
      (fun l u hl => h l u (h₁.trans hl)) (by push_cast at hN;linarith)
    have hm := h _ _ le_rfl h₁ h₂ (by linarith)
    have hleft {E : Type} [NormedAddCommGroup E] {p : ℝ → E}
        (hi : IntegrableOn p (Icc a b)) : IntervalIntegrable p volume a (a+d) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le h₁).mpr
        (hi.mono_set (Icc_subset_Icc_right h₂))
    have hright {E : Type} [NormedAddCommGroup E] {p : ℝ → E}
        (hi : IntegrableOn p (Icc a b)) : IntervalIntegrable p volume (a+d) b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le h₂).mpr
        (hi.mono_set (Icc_subset_Icc_left h₁))
    rw [← intervalIntegral.integral_add_adjacent_intervals (hleft hf) (hright hf),
      ← intervalIntegral.integral_add_adjacent_intervals (hleft hg) (hright hg)]
    refine (norm_add_le _ _).trans ((add_le_add hm hp).trans_eq ?_)
    ring

theorem freeze {a b C η A : ℝ} (hab : a ≤ b) (hA : |A| ≤ 1)
    {f p : ℝ → ℂ} (hf : IntervalIntegrable f volume a b) (hp : Continuous p)
    (hb : ‖∫ x in a..b, p x‖ ≤ C)
    (he : ∀ x ∈ Icc a b, ‖f x - A * p x‖ ≤ η) :
    ‖∫ x in a..b, f x‖ ≤ C + η*(b-a) := by
  have h₀ := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun x => f x - A * p x)
    (a := a) (b := b) (C := η) (fun x hx => he _ (by
      rw [← uIcc_of_le hab];exact uIoc_subset_uIcc hx))
  rw [intervalIntegral.integral_sub hf ((hp.intervalIntegrable _ _).const_mul _),
    intervalIntegral.integral_const_mul,abs_of_nonneg (sub_nonneg.mpr hab)] at h₀
  have h₁ : ‖(A:ℂ) * ∫ x in a..b, p x‖ ≤ C := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hA).trans hb
  have h₂ := norm_add_le ((A:ℂ) * ∫ x in a..b, p x)
    ((∫ x in a..b, f x) - (A:ℂ) * ∫ x in a..b, p x)
  rw [add_sub_cancel] at h₂
  exact h₂.trans (add_le_add h₁ h₀)

variable {m : ℕ}

theorem sliced_real {g : Vec (m+1) → ℝ} (j : Fin (m+1)) {l u : Vec (m+1)}
    (hg : IntegrableOn g (Icc l u)) :
    IntegrableOn (fun w => ∫ x in Icc (l j) (u j), g (slice j x w))
      (Icc (omitAt j l) (omitAt j u)) ∧
    (∫ t in Icc l u, g t) = ∫ w in Icc (omitAt j l) (omitAt j u),
        ∫ x in Icc (l j) (u j), g (slice j x w) := by
  let e : ℝ × Vec m ≃ᵐ Vec (m+1) := (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j).symm
  have hp : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) j).symm _
  have hs : e ⁻¹' Icc l u = Icc (l j) (u j) ×ˢ Icc (omitAt j l) (omitAt j u) := by
    ext p; exact slice_mem j p.1 p.2 l u
  have hr := hp.restrict_preimage (s := Icc l u) measurableSet_Icc
  have hi := (hr.integrable_comp_emb e.measurableEmbedding).mpr hg
  rw [hs,Measure.volume_eq_prod,← Measure.prod_restrict] at hi
  refine ⟨hi.integral_prod_right,?_⟩
  rw [← hr.integral_comp' g,hs,Measure.volume_eq_prod,← Measure.prod_restrict]
  exact integral_prod_symm (g ∘ e) hi

theorem slice_error {f : Vec (m+1) → ℂ} {g : Vec (m+1) → ℝ}
    (j : Fin (m+1)) {l u : Vec (m+1)}
    (hf : IntegrableOn f (Icc l u)) (hg : IntegrableOn g (Icc l u))
    (hl : ∀ i, u i - l i ≤ 1) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ w ∈ Icc (omitAt j l) (omitAt j u),
      ‖∫ x in Icc (l j) (u j), f (slice j x w)‖ ≤
        C + ∫ x in Icc (l j) (u j), g (slice j x w)) :
    ‖∫ t in Icc l u, f t‖ ≤ C + ∫ t in Icc l u, g t := by
  obtain ⟨hi,he⟩ := sliced_real j hg
  rw [integral_slice j hf,he]
  apply (norm_integral_le_integral_norm _).trans
  have hv : IntegrableOn (fun _ => C) (Icc (omitAt j l) (omitAt j u)) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  have hm := integral_mono_of_nonneg
    (Eventually.of_forall (fun _ => norm_nonneg _)) (hv.add hi) (ae_restrict_of_forall_mem
      measurableSet_Icc h)
  refine hm.trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hv hi,setIntegral_const,smul_eq_mul]
  exact add_le_add_left (mul_le_of_le_one_left hc (box_volume fun i => hl (j.succAbove i))) _

#print axioms partition
#print axioms slice_error
end Flandrin.FixedCount.Oscillation
