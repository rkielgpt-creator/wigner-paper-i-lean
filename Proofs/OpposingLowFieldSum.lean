module
public import OpposingLowFieldTriple

@[expose] public section

/-! Summing all dyadic triples in a single Cartesian norm, with no angular count factor. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell
open OpposingCutoff.Small (Four)

variable {ι : Type*}
variable {a b K C R D : ℝ} {A : Params → ℕ → Operator ℝ}
variable {w : ℕ} {k m : ℤ}
variable {B : ℤ → Operator Four} {Q : ℤ → Symbol Four}
variable {P : Finset ι} {G : ι → TubeAngularL2} {v : ι → Data ℝ}

theorem EnergyBlocks.sum_field_ratio (h : EnergyBlocks a b K C A)
    (hQ : Overlap Q D) (hB : Left B Q)
    (hoG : OrthogonalFactors P G) (hpv : PositiveInput P v)
    (hw : b ≤ a*2^w) (hR : 0 < R) (n : ι → ℕ) (I : Finset Triple)
    (hf : ∀ p ∈ I, LargeDetuning K (dyadicParams R p) ∧ rhoIndex p = k) :
    ‖∑ p ∈ I, fieldBlock A B Q P G v R n p‖ ≤
      D*C*overlapFactor w*‖liftedField P G v‖*ratioCost*dyadic k := by
  have hc := h.bound
  have hd := hQ.nonneg
  have hk := dyadic_pos k
  have hov : 0 ≤ overlapFactor w := sqrt_nonneg _
  let M := D*(C*dyadic k)*overlapFactor w*‖liftedField P G v‖
  have hM : 0 ≤ M := by unfold M; positivity
  let F := fieldBlock A B Q P G v R n
  let S := I.filter (fun p => etaIndex p ≤ 5)
  let T := I.filter (fun p => ¬ etaIndex p ≤ 5)
  have hh : ∀ i ∈ S.image etaIndex, i ≤ 5 := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
    exact (Finset.mem_filter.mp hp).2
  have hS : ‖∑ p ∈ S, F p‖ ≤ M*(8*√(dyadic 5)*gridCost) := by
    refine sum_group_bounds S etaIndex F (fun i => 8*√(dyadic i)) hM (grid_short _ hh) ?_
    intro m _
    rw [show M*(8*√(dyadic m)) = D*(C*dyadic k*(8*√(dyadic m)))*overlapFactor w*‖liftedField P G v‖ by
      unfold M; ring]
    apply h.short_field hQ hB hoG hpv hw hR n
    intro p hp
    obtain ⟨hp,hm⟩ := Finset.mem_filter.mp hp
    obtain ⟨hs,hk⟩ := hf p (Finset.mem_filter.mp hp).1
    exact ⟨hs,hk,hm⟩
  have hT : ‖∑ p ∈ T, F p‖ ≤ M*(2*gridCost) := by
    refine sum_group_bounds T detuneIndex F (fun i => detuneWeight (R*dyadic i))
      hM (grid_detuning hR _) ?_
    intro m _
    rw [show M*detuneWeight (R*dyadic m) =
      D*(C*dyadic k*detuneWeight (R*dyadic m))*overlapFactor w*‖liftedField P G v‖ by unfold M; ring]
    apply h.long_field hQ hB hoG hpv hw hR n
    intro p hp
    obtain ⟨hp,hm⟩ := Finset.mem_filter.mp hp
    obtain ⟨hi,ht⟩ := Finset.mem_filter.mp hp
    obtain ⟨hs,hk⟩ := hf p hi
    exact ⟨hs,hk,ht,hm⟩
  rw [← Finset.sum_filter_add_sum_filter_not I (fun p => etaIndex p ≤ 5)]
  refine (norm_add_le _ _).trans ((add_le_add hS hT).trans_eq ?_)
  unfold M ratioCost
  ring

theorem EnergyBlocks.sum_field (h : EnergyBlocks a b K C A)
    (hQ : Overlap Q D) (hB : Left B Q)
    (hoG : OrthogonalFactors P G) (hpv : PositiveInput P v)
    (hw : b ≤ a*2^w) (hK : 1 ≤ K) (hR : 0 < R) (n : ι → ℕ) (I : Finset Triple)
    (hf : ∀ p ∈ I, LargeDetuning K (dyadicParams R p)) :
    ‖∑ p ∈ I, fieldBlock A B Q P G v R n p‖ ≤
      D*C*overlapFactor w*‖liftedField P G v‖*ratioCost*gridCost := by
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
  apply h.sum_field_ratio hQ hB hoG hpv hw hR n
  intro p hp
  obtain ⟨hi,hk⟩ := Finset.mem_filter.mp hp
  exact ⟨hf p hi,hk⟩

end Flandrin.OpposingTemporal.Stationary.Low
