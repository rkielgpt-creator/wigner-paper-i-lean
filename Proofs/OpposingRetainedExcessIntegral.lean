module
public import OpposingRetainedExcess

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open Set MeasureTheory Flandrin.OpposingGlobal Flandrin.OpposingShell
open scoped InnerProductSpace SchwartzMap

theorem retained_high_integral {A : ℝ × ℝ → PhysOp 4} (hA : Integrable A volume)
    (e L R : ℝ) (t : Finset ℕ) (w : ℕ → Finset ℕ) :
    retainedIntegral A (retainedHighMask e L R t w) =
      ∑ m ∈ t, ∑ k ∈ w m,
        retainedIntegral A (retainedBandMask e L R retainedShell (unequalQ m) k) := by
  let H (m : ℕ) := retainedBandMask e L R retainedShell (unequalQ m)
  have hh (m k : ℕ) : Integrable (retainedMasked A (H m k)) volume :=
    retained_band_integrable k hA retained_shell_smooth.continuous retained_shell_range
  have hsum (S : Finset ℕ) (M : ℕ → ℝ × ℝ → ℝ)
      (h : ∀ i, Integrable (retainedMasked A (M i)) volume) :
      Integrable (retainedMasked A (fun p => ∑ i ∈ S, M i p)) volume := by
    classical
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have hz : retainedMasked A (fun _ => 0) = (fun _ => 0) := by
        funext p
        rw [retainedMasked,Complex.ofReal_zero]
        exact zero_smul ℂ (A p)
      rw [hz]
      exact integrable_zero (ℝ × ℝ) (PhysOp 4) volume
    | @insert i S his ih =>
      refine ((h i).add ih).congr ?_
      filter_upwards with p
      simp only [retainedMasked,Pi.add_apply,Finset.sum_insert his,Complex.ofReal_add]
      exact (add_smul _ _ _).symm
  let J (m : ℕ) (p : ℝ × ℝ) := ∑ k ∈ w m, H m k p
  have hj (m : ℕ) : Integrable (retainedMasked A (J m)) volume := hsum (w m) _ (hh m)
  refine (retained_integral_sum (m:=J) t (fun m _ => hj m)).trans ?_
  exact Finset.sum_congr rfl fun m _ => retained_integral_sum (w m) (fun k _ => hh m k)

theorem retained_high_realization {e L R : ℝ} {j : ℕ} {χ : ℝ → ℝ} {hR : 1 ≤ R}
    (hi : Integrable (retainedAction e R hR j χ) volume) (l : ℝ) (n : ℕ)
    (t : Finset ℕ) (w : ℕ → Finset ℕ) :
    RetainedSubsetRealization e L R l j χ n ∅ t w (fun _ => 1)
      (retainedIntegral (retainedAction e R hR j χ) (retainedHighMask e L R t w)) := by
  intro ℓ h g v f _ _ _ _
  rw [retained_high_integral hi]
  simp only [op_sum_apply,inner_sum,retainedWeylSum,Finset.sum_empty,zero_add]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro k _
  have hq := zero_lt_one.trans_le (unequalQ_one_le m)
  refine retained_full_band k (mul_pos hq (by norm_num : (0:ℝ)<1/2))
    (retained_band_integrable k hi retained_shell_smooth.continuous retained_shell_range)
    ?_ h _ v f
  intro τ hτ hn
  have H := retained_shell_support _ hn
  rw [abs_of_pos (div_pos hτ hq),le_div_iff₀ hq,div_le_iff₀ hq] at H
  rw [mul_comm,mul_comm (unequalQ m) 2]
  exact H

/-- Discard only complete temporal cells. No absolute estimate is made
for a spatial energy multiplier. -/
theorem retained_excess_uniform {e L R l H δ : ℝ} {n N K j : ℕ} {χ : ℝ → ℝ}
    {t : Finset ℕ} {w : ℕ → Finset ℕ}
    (he : 0 < e) (hR : 1 ≤ R) (hl : 0 < l) (hl' : l ≤ 1/2) (hH : 0 < H)
    (hδ : δ ≤ 1/(16*shearB e)) (hj : j ≤ 2) (hχ : Continuous χ)
    (hb : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (hz : ∀ x, δ < |x| → χ x = 0)
    (hn : n ≤ N) (ht : t ⊆ Finset.Ioc n N) (hw : ∀ m ∈ t, w m ⊆ Finset.range K)
    (hex : ∀ m ∈ t, ∀ k ∈ w m, H < unequalQ m * unequalEta k) :
    ‖retainedIntegral (retainedAction e R hR j χ) (retainedHighMask e L R t w)‖ ≤
      retainedAllowance e (H/4) := by
  let M := retainedHighMask e L R t w
  refine mask_remainder_uniform (a:=1/2) (c:=H/4) χ he hR hδ hj hχ hb hz (by norm_num) (by positivity)
    (fun p => (M p:ℂ)) (Complex.measurable_ofReal.comp (retained_high_mask_measurable _ _ _ _ _)) ?_ ?_
  · intro p
    have h : M p ∈ Icc (0:ℝ) 1 := retained_high_mask_range hl hl' hn ht hw p
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h.1]
    exact h.2
  · intro p hp
    exact (congrArg Complex.ofReal (retained_excess_vanish hR hex hp)).trans Complex.ofReal_zero

#print axioms retained_high_integral
#print axioms retained_high_realization
#print axioms retained_excess_uniform
end Wigner.Opposing.Tube
