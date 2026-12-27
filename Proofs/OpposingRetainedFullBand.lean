module
public import OpposingRetainedBandIntegral

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin Flandrin.OpposingGlobal
open scoped InnerProductSpace SchwartzMap

/-- Unpartitioned spatial energy corresponds exactly to the physical
tube on each frequency band, with no auxiliary truncation. -/
theorem retained_full_band {e L R q l u : ℝ} {j : ℕ} {χ χz : ℝ → ℝ}
    {hR : 1 ≤ R} (k : ℕ) (hql : 0 < q*l)
    (hi : Integrable (retainedMasked (retainedAction e R hR j χ)
      (retainedBandMask e L R χz q k)) volume)
    (hs : ∀ τ : ℝ, 0 < τ → χz (τ/q) ≠ 0 → τ ∈ Icc (q*l) (q*u))
    (h g : TubeAngularL2) (v f : 𝓢(ℝ,ℂ)) :
    ⟪retainedPhysicalTensor h (v.toLp 2 volume),
      retainedIntegral (retainedAction e R hR j χ) (retainedBandMask e L R χz q k)
        (retainedPhysicalTensor g (f.toLp 2 volume))⟫_ℂ =
    retainedWeylBand e L j χ retainedCut χz retainedShell (fun _ => 1)
      R q (unequalEta k) l u h g v f := by
  rw [retained_integral_pair hi,retainedWeylBand]
  have hsub : Icc (q*l) (q*u) ⊆ Ioi (0:ℝ) := fun _ hx => hql.trans_le hx.1
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub ?_).trans ?_
  · intro τ hτ
    have h0 : χz (τ/q) = 0 := by_contra fun hh => hτ.2 (hs τ hτ.1 hh)
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t _
    simp [retainedMasked,retainedBandMask,h0]
  · apply setIntegral_congr_fun measurableSet_Icc
    intro τ _
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    have hsmul (x : ℂ) (B : PhysOp 4) (y : PhysicalH 4) : (x • B) y = x • B y := rfl
    rw [retainedMasked,retainedAction,tubeWeightedAction,
      hsmul,hsmul,hsmul,
      inner_smul_right,inner_smul_right,inner_smul_right,retained_test_kernel e τ t hR,
      tubeCoordinate,abs_of_pos (mem_Ioi.mp ht)]
    simp only [retainedBandMask,retainedTime,retainedCore,retainedOriginalMask,one_div,
      Complex.ofReal_mul,Complex.ofReal_one,Complex.ofReal_sub]
    ring

theorem retained_far_integral {A : ℝ × ℝ → PhysOp 4} (hA : Integrable A volume)
    {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1/2) {n N : ℕ} (hn : n ≤ N) (K : ℕ) (e L R : ℝ) :
    retainedIntegral A (retainedFar e L R l N K) =
      (∑ k ∈ Finset.range K, retainedIntegral A (retainedBandMask e L R
        (retainedIntermediate l n) 1 k)) +
      (∑ m ∈ Finset.Ioc n N, ∑ k ∈ Finset.range K,
        retainedIntegral A (retainedBandMask e L R retainedShell (unequalQ m) k)) := by
  let s := Finset.range K
  let t := Finset.Ioc n N
  let I := retainedBandMask e L R (retainedIntermediate l n) 1
  let H (m : ℕ) := retainedBandMask e L R retainedShell (unequalQ m)
  have hi (k : ℕ) : Integrable (retainedMasked A (I k)) volume :=
    retained_band_integrable k hA (retained_intermediate_smooth l n).continuous
      (retained_intermediate_range hl hl' n)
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
  let J (m : ℕ) (p : ℝ × ℝ) := ∑ k ∈ s, H m k p
  have hj (m : ℕ) : Integrable (retainedMasked A (J m)) volume := hsum s _ (hh m)
  rw [show retainedFar e L R l N K = (fun p => (∑ k ∈ s, I k p) + ∑ m ∈ t, J m p) from
    funext (retained_far_partition hn K e L R l),
    retained_integral_add (hsum s I hi) (hsum t J hj),
    retained_integral_sum s (fun i _ => hi i),retained_integral_sum t (fun m _ => hj m)]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun m _ =>
    retained_integral_sum s (fun i _ => hh m i))

#print axioms retained_full_band
#print axioms retained_far_integral
end Wigner.Opposing.Tube
