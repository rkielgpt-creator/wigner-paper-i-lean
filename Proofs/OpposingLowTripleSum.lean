module
public import OpposingLowTriple

@[expose] public section

/-! Arbitrary finite sums of retained physical harmonic blocks in the
η ≥ Kρ range of §6.8. Each finite sum uses its own sets of occupied
indices, so no rectangular truncation or fixed parity is required. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell

theorem sum_group_bounds {E : Type*} [NormedAddCommGroup E]
    (I : Finset Triple) (j : Triple → ℤ) (f : Triple → E)
    (g : ℤ → ℝ) {M T : ℝ} (hM : 0 ≤ M)
    (hg : ∑ k ∈ I.image j, g k ≤ T)
    (hf : ∀ k ∈ I.image j, ‖∑ p ∈ I with j p = k, f p‖ ≤ M*g k) :
    ‖∑ p ∈ I, f p‖ ≤ M*T := by
  have he := Finset.sum_fiberwise_of_maps_to
    (show ∀ p ∈ I, j p ∈ I.image j from fun p hp => Finset.mem_image_of_mem _ hp) f
  rw [← he]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hf).trans ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hg hM

variable {a b K C R D : ℝ} {A : Params → ℕ → Operator ℝ}
variable {w : ℕ} {k : ℤ}
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
variable {B : ℤ → Operator X} {Q : ℤ → Symbol X} {U : ℤ → Data ℝ →L[ℂ] Data X}

def ratioCost := 8*√(dyadic 5)*gridCost + 2*gridCost

theorem ratioCost_nonneg : 0 ≤ ratioCost := by
  have := gridCost_pos
  unfold ratioCost
  positivity

theorem EnergyBlocks.sum_fixed_rho_ratio (h : EnergyBlocks a b K C A)
    (hQ : Overlap Q D) (hB : Left B Q) (hU : ∀ i, ‖U i‖ ≤ 1)
    (hw : b ≤ a*2^w) (hR : 0 < R) (n : ℕ) (I : Finset Triple)
    (hf : ∀ p ∈ I, LargeDetuning K (dyadicParams R p) ∧ rhoIndex p = k) :
    ‖∑ p ∈ I, harmonicBlock A B Q U R n p‖ ≤
      D*C*overlapFactor w*ratioCost*dyadic k := by
  have hc := h.bound
  have hd := hQ.nonneg
  have hk := dyadic_pos k
  have hov : 0 ≤ overlapFactor w := sqrt_nonneg _
  let M := D*(C*dyadic k)*overlapFactor w
  have hM : 0 ≤ M := by unfold M; positivity
  let F := harmonicBlock A B Q U R n
  let S := I.filter (fun p => etaIndex p ≤ 5)
  let T := I.filter (fun p => ¬ etaIndex p ≤ 5)
  have hh : ∀ i ∈ S.image etaIndex, i ≤ 5 := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
    exact (Finset.mem_filter.mp hp).2
  have hS : ‖∑ p ∈ S, F p‖ ≤ M*(8*√(dyadic 5)*gridCost) := by
    refine sum_group_bounds S etaIndex F (fun i => 8*√(dyadic i)) hM (grid_short _ hh) ?_
    intro m _
    rw [show M*(8*√(dyadic m)) = D*(C*dyadic k*(8*√(dyadic m)))*overlapFactor w by
      unfold M; ring]
    apply h.short_group hQ hB hU hw hR n
    intro p hp
    obtain ⟨hp,hm⟩ := Finset.mem_filter.mp hp
    obtain ⟨hs,hk⟩ := hf p (Finset.mem_filter.mp hp).1
    exact ⟨hs,hk,hm⟩
  have hT : ‖∑ p ∈ T, F p‖ ≤ M*(2*gridCost) := by
    refine sum_group_bounds T detuneIndex F (fun i => detuneWeight (R*dyadic i))
      hM (grid_detuning hR _) ?_
    intro m _
    rw [show M*detuneWeight (R*dyadic m) =
      D*(C*dyadic k*detuneWeight (R*dyadic m))*overlapFactor w by unfold M; ring]
    apply h.long_group hQ hB hU hw hR n
    intro p hp
    obtain ⟨hp,hm⟩ := Finset.mem_filter.mp hp
    obtain ⟨hi,ht⟩ := Finset.mem_filter.mp hp
    obtain ⟨hs,hk⟩ := hf p hi
    exact ⟨hs,hk,ht,hm⟩
  rw [← Finset.sum_filter_add_sum_filter_not I (fun p => etaIndex p ≤ 5)]
  refine (norm_add_le _ _).trans ((add_le_add hS hT).trans_eq ?_)
  unfold M ratioCost
  ring

/-- The full η ≥ Kρ sum after the radial output Fourier localization.
U may be any contraction into the target space, independently at each q.
The multiplier on the left can be any commuting contraction. -/
theorem EnergyBlocks.triple_sum (h : EnergyBlocks a b K C A)
    (hQ : Overlap Q D) (hB : Left B Q) (hU : ∀ i, ‖U i‖ ≤ 1)
    (hw : b ≤ a*2^w) (hK : 1 ≤ K) (hR : 0 < R) (n : ℕ) (I : Finset Triple)
    (hf : ∀ p ∈ I, LargeDetuning K (dyadicParams R p)) :
    ‖∑ p ∈ I, harmonicBlock A B Q U R n p‖ ≤
      D*C*overlapFactor w*ratioCost*gridCost := by
  have hc := h.bound
  have hd := hQ.nonneg
  have hov : 0 ≤ overlapFactor w := sqrt_nonneg _
  have hr := ratioCost_nonneg
  have hg : ∀ k ∈ I.image rhoIndex, k ≤ 0 := by
    intro k hk
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hk
    exact rhoIndex_nonpos hK (hf p hp)
  refine sum_group_bounds I rhoIndex _ dyadic (by positivity) (grid_ratio _ hg) ?_
  intro k _
  apply h.sum_fixed_rho_ratio hQ hB hU hw hR n
  intro p hp
  obtain ⟨hi,hk⟩ := Finset.mem_filter.mp hp
  exact ⟨hf p hi,hk⟩

end Flandrin.OpposingTemporal.Stationary.Low
