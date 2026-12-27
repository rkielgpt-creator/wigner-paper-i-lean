module
public import OpposingRetainedSubset

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open Set MeasureTheory Flandrin.OpposingGlobal

def retainedHighMask (e L R : ℝ) (t : Finset ℕ) (w : ℕ → Finset ℕ) (p : ℝ × ℝ) : ℝ :=
  ∑ m ∈ t, ∑ k ∈ w m, retainedBandMask e L R retainedShell (unequalQ m) k p

theorem retained_high_mask_measurable (e L R : ℝ) (t : Finset ℕ) (w : ℕ → Finset ℕ) :
    Measurable (retainedHighMask e L R t w) := by
  have hc := retained_cut_smooth.continuous.measurable
  have hs := retained_shell_smooth.continuous.measurable
  unfold retainedHighMask retainedBandMask retainedTime retainedCore center gamma
  fun_prop

theorem retained_high_mask_range {e L R l : ℝ} {t : Finset ℕ} {w : ℕ → Finset ℕ} {n N K : ℕ}
    (hl : 0 < l) (hl' : l ≤ 1/2) (hn : n ≤ N) (ht : t ⊆ Finset.Ioc n N)
    (hw : ∀ m ∈ t, w m ⊆ Finset.range K) (p : ℝ × ℝ) :
    retainedHighMask e L R t w p ∈ Icc (0:ℝ) 1 := by
  have hpos (χz : ℝ → ℝ) (hz : ∀ x, 0 ≤ χz x) (q : ℝ) (k : ℕ) :
      0 ≤ retainedBandMask e L R χz q k p :=
    mul_nonneg (mul_nonneg (mul_nonneg (hz _) (retained_shell_range _).1)
      (sub_nonneg.mpr (retained_cut_range _).2)) (sub_nonneg.mpr (retained_cut_range _).2)
  have hp := hpos retainedShell (fun x => (retained_shell_range x).1)
  refine ⟨Finset.sum_nonneg fun m _ => Finset.sum_nonneg (fun k _ => hp _ k),?_⟩
  refine le_trans ?_ (retained_window_range hl hl' e L R N K p).2.2.1.2
  rw [retained_far_partition hn]
  refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun k _ =>
    hpos (retainedIntermediate l n) (fun x => (retained_intermediate_range hl hl' n x).1) 1 k) ?_
  refine (Finset.sum_le_sum (s:=t) (fun m hm =>
    Finset.sum_le_sum_of_subset_of_nonneg (hw m hm) (fun k _ _ => hp (unequalQ m) k))).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg ht
    (fun m _ _ => Finset.sum_nonneg (fun k _ => hp (unequalQ m) k))

theorem retained_excess_vanish {e L R H : ℝ} {t : Finset ℕ} {w : ℕ → Finset ℕ}
    (hR : 1 ≤ R) (hw : ∀ m ∈ t, ∀ k ∈ w m, H < unequalQ m * unequalEta k)
    {p : ℝ × ℝ} (hp : p ∈ criticalRegion e R (1/2) (H/4)) :
    retainedHighMask e L R t w p = 0 := by
  obtain ⟨hτ,_,_,hd⟩ := (criticalRegion_mem _ _ _ _ _).mp hp
  have hR0 := zero_lt_one.trans_le hR
  have hτ₀ := lt_trans (by positivity) hτ
  refine Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun k hk => ?_
  by_contra hn
  have hq := zero_lt_one.trans_le (unequalQ_one_le m)
  have hη := (unequalEta_mem k).1
  have hm' := left_ne_zero_of_mul (left_ne_zero_of_mul hn)
  have hz := (retained_shell_support _ (left_ne_zero_of_mul hm')).1
  have hg := (retained_shell_support _ (right_ne_zero_of_mul hm')).1
  rw [abs_div,abs_of_pos hq,le_div_iff₀ hq] at hz
  rw [abs_div,abs_of_pos hη,le_div_iff₀ hη] at hg
  linarith only [mul_le_mul hz hg (by positivity) (abs_nonneg _),hw m hm k hk,hd]

#print axioms retained_high_mask_measurable
#print axioms retained_high_mask_range
#print axioms retained_excess_vanish
end Wigner.Opposing.Tube
