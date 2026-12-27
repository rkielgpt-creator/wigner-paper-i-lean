module
public import OpposingShellPhysical

@[expose] public section

/-! §§6.8–6.9. Reindex the localization error by the actual dyadic
frequency, and pay the two ordered remainder sums using one uniform
estimate with a commuting multiplier on the left. -/
noncomputable section
namespace Flandrin.OpposingShell
open MeasureTheory Set InverseCutoff OpposingGlobal OpposingGlobal.Swap
open OpposingCutoff.Small Wigner.Opposing.Tube OpposingTemporal.Stationary.Low
open scoped Real

variable {ε γ₀ s a R δ μ A M C J : ℝ} {j : ℕ} {χ : ℝ → ℝ}

/-- After insertion of the leading Fourier cutoff, the same family
of synthesis estimates controls both terms produced by the swap. -/
theorem physical_remainder_pair (I : Finset ℤ) (P : ℤ → Cutoff 4)
    (G : ℤ → PhysOp 4) (Q : ℤ → Symbol Four) (ε : ℝ)
    (he : ∑ i ∈ I, ‖physicalCoordinates (G i) -
        (freqOp (Q i)).comp (physicalCoordinates (G i))‖ ≤ J)
    (hc : ∀ L : ℤ → Operator Four, Left L Q →
        ‖∑ i ∈ I, (synthesisOp L Q i).comp (physicalCoordinates (G i))‖ ≤ C) :
    ‖∑ i ∈ I, G i‖ ≤ C+J ∧
    ‖∑ i ∈ I, (transform 4 ε (P i).position).comp (G i)‖ ≤ C+J := by
  rw [physicalCoordinates_sum,physicalCoordinates_sum]
  simp only [physicalCoordinates_comp]
  exact remainder_pair I (swap_left ε P Q) he hc

theorem sum_low_dyadic {I : Finset ℤ} {d : ℝ}
    (hL : ∀ i ∈ I, 1 ≤ M * dyadic i) (hd : 0 ≤ d) (f : ℤ → ℝ)
    (hf : ∀ i ∈ I, ∀ n : ℕ, (2:ℝ)^n ≤ M * dyadic i → f i ≤ d * (1/2:ℝ)^n) :
    ∑ i ∈ I, f i ≤ d * 2 := by
  rcases I.eq_empty_or_nonempty with rfl|h
  · rw [Finset.sum_empty]
    positivity
  let o := I.min' h
  let n := fun i : ℤ => (i-o).toNat
  have hlo (i) (hi : i ∈ I) : o ≤ i := Finset.min'_le _ _ hi
  have hinj : InjOn n (I : Set ℤ) := by
    intro i hi k hk he
    have hi' := hlo i hi
    have hk' := hlo k hk
    unfold n at he
    omega
  have hi (i : ℤ) (hi : i ∈ I) : (2:ℝ)^(n i) ≤ M * dyadic i := by
    have ho := hL o (I.min'_mem h)
    have hpow : dyadic i = dyadic o * (2:ℝ)^(n i) := by
      have h₀ := hlo i hi
      rw [dyadic,dyadic,← zpow_natCast,← zpow_add₀ (by norm_num)]
      congr 1
      unfold n
      omega
    rw [hpow,← mul_assoc]
    exact le_mul_of_one_le_left (by positivity) ho
  refine (Finset.sum_le_sum (fun i h => hf i h (n i) (hi i h))).trans ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hd
  simpa only [Finset.sum_image hinj] using geometric_le (I.image n)

def inputWindow (a R M : ℝ) (i : ℤ) : Cutoff 4 :=
  (annularMask a R).physical 4 (dyadic i * √M)

def lowBlocks (ε : ℝ) (hM : 0 < M) (j : ℕ) (χ : ℝ → ℝ) (m : ℤ → ℝ × ℝ → ℂ) :=
  block 4 ε (one_div_pos.mpr hM) M j χ ∘ m

def lowRemainder (ε : ℝ) (hM : 0 < M) (j : ℕ) (χ : ℝ → ℝ)
    (m : ℤ → ℝ × ℝ → ℂ) (s a R : ℝ) :=
  remainder (diskPosition s M) (lowBlocks ε hM j χ m)
    (fun i => (inputWindow a R M i).position)

/-- D depends only on the fixed window, cutoffs, ε and j. The two
remaining costs J and C are the error of inserting Q on G and the
uniform synthesis constant for the retained large-output part. -/
theorem physical_low_reduction (w : LowWindow (paperB ε) δ μ A a R)
    (hc : SupportChoice A R (shellInner ε a) s γ₀)
    (hg : γ₀ ≤ δ) (hε : 0 < ε) (hj : j ≤ 2) (hχ : Continuous χ)
    (hs : tsupport χ ⊆ Icc (-(1/(16*shearB ε))) (1/(16*shearB ε))) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ M : ℝ, ∀ hM : 0 < M, 1 ≤ M →
      ∀ (I : Finset ℤ) (m : ℤ → ℝ × ℝ → ℂ),
      (∀ i ∈ I, dyadic i ≤ δ) → (∀ i ∈ I, 1 ≤ M * dyadic i) →
      (∀ i ∈ I, LowMask (paperB ε) (dyadic i) γ₀ (m i)) →
      let G := lowRemainder ε hM j χ m s a R
      ∀ (Q : ℤ → Symbol Four) (C J : ℝ),
      (∑ i ∈ I, ‖physicalCoordinates (G i) -
        (freqOp (Q i)).comp (physicalCoordinates (G i))‖ ≤ J) →
      (∀ L : ℤ → Operator Four, Left L Q →
        ‖∑ i ∈ I, (synthesisOp L Q i).comp (physicalCoordinates (G i))‖ ≤ C) →
      ‖∑ i ∈ I, lowBlocks ε hM j χ m i‖ ≤ 2*(C+J) + D := by
  obtain ⟨d,hd,ht⟩ := physical_shell_error w hc hg hε hj hχ hs
  refine ⟨d*2,by positivity,?_⟩
  intro M hM hM₁ I m hq hL hm G Q C J hJ hC
  obtain ⟨hG,hP⟩ := physical_remainder_pair I (inputWindow a R M) G Q ε hJ hC
  let H := lowBlocks ε hM j χ m
  let P := fun i => (inputWindow a R M i).position
  have he : ∑ i ∈ I, ‖(transform 4 ε (P i)).comp
      (smallOutput (diskPosition s M) H P i)‖ ≤ d * 2 := by
    apply sum_low_dyadic hL hd
    intro i hi n hn
    exact ht M hM hM₁ (dyadic i) (dyadic_pos i) (hq i hi) n hn (m i) (hm i hi)
  refine (ordered_bound ε I (diskPosition s M) H P
    (fun i _ => transform_block 4 ε _ M j χ (m i)) (Cutoff.position_norm _) hG hP he).trans_eq ?_
  ring

#print axioms physical_remainder_pair
#print axioms sum_low_dyadic
#print axioms physical_low_reduction
end Flandrin.OpposingShell
