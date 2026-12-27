module
public import OpposingLowWidePartition

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin.OpposingGlobal Flandrin.OpposingShell Flandrin.OpposingGlobal.Swap

def retainedWideOp (e L R l c q K : ℝ) (hR : 1 ≤ R) (j : ℕ) (χ : ℝ → ℝ) : PhysOp 4 :=
  retainedIntegral (retainedAction e R hR j χ) (retainedWideBand e L R l c q K)

theorem retained_wide_swap (e L R l c q K : ℝ) (hR : 1 ≤ R) (j : ℕ) (χ : ℝ → ℝ) :
    transform 4 e (retainedWideOp e L R l c q K hR j χ) =
      retainedWideOp e L R l c q K hR j χ := by
  let m := retainedQuadrant.indicator (fun p => (retainedWideBand e L R l c q K p : ℂ))
  have he : retainedWideOp e L R l c q K hR j χ =
      block 4 e (inv_pos.mpr (zero_lt_one.trans_le hR)) R j χ m := by
    have hQ : MeasurableSet retainedQuadrant :=
      (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_const measurable_snd)
    rw [retainedWideOp,retainedIntegral,←integral_indicator hQ,block]
    apply integral_congr_ae
    filter_upwards with p
    unfold m
    by_cases hp : p ∈ retainedQuadrant
    · rw [indicator_of_mem hp,indicator_of_mem hp]; rfl
    · rw [indicator_of_notMem hp,indicator_of_notMem hp]
      exact (zero_smul ℂ (retainedAction e R hR j χ p)).symm
  rw [he,transform_block]

theorem retained_wide_integral {e L R l c δ : ℝ} {j : ℕ} {χ : ℝ → ℝ}
    (hR : 1 ≤ R) (hl : 0 < l) (hc : 0 < c) (hsmall : 4*shearB e*l ≤ c)
    (hδ : δ ≤ 1/(16*shearB e)) (hz : ∀ x, δ < |x| → χ x = 0)
    (hi : Integrable (retainedAction e R hR j χ) volume) :
    ∃ I J : Finset ℤ,
      (∀ i ∈ I, 1/2 ≤ R*dyadic i ∧ dyadic i ≤ 4*l) ∧
      (∀ k ∈ J, c/8 ≤ dyadic k ∧ dyadic k ≤ 8*R) ∧
      retainedIntegral (retainedAction e R hR j χ) (retainedLowWide e L R l c) =
        ∑ k ∈ J, ∑ i ∈ I, retainedWideOp e L R l c (dyadic i) (dyadic k) hR j χ := by
  obtain ⟨I,J,hI,hJ,hs⟩ := retained_wide_partition (L:=L)
    (zero_lt_one.trans_le hR) hl hc hsmall hδ
  refine ⟨I,J,hI,hJ,?_⟩
  let A := retainedAction e R hR j χ
  let m (i k : ℤ) := retainedWideBand e L R l c (dyadic i) (dyadic k)
  have hi' (k i : ℤ) : IntegrableOn (retainedMasked A (m i k)) retainedQuadrant :=
    (retained_integrable_mask hi (retained_wide_band_measurable _ _ _ _ _ _ _)
      (retained_wide_band_range _ _ _ _ _ _ _)).integrableOn
  have he (k : ℤ) : ∑ i ∈ I, retainedWideOp e L R l c (dyadic i) (dyadic k) hR j χ =
      ∫ p in retainedQuadrant, ∑ i ∈ I, retainedMasked A (m i k) p :=
    (integral_finsetSum I (fun i _ => hi' k i)).symm
  simp_rw [he]
  rw [← integral_finsetSum J (fun k _ => integrable_finsetSum I (fun i _ => hi' k i))]
  apply setIntegral_congr_fun
  · exact (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd)
  intro p hp
  change (retainedLowWide e L R l c p:ℂ) • A p =
    ∑ k ∈ J, ∑ i ∈ I, (m i k p:ℂ) • A p
  by_cases ht : absoluteTubeCond e δ p
  · rw [←hs p hp ht]
    have heq (s : Finset ℤ) (f : ℤ → ℂ) : (∑ i ∈ s, f i) • A p = ∑ i ∈ s, f i • A p := by
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact zero_smul ℂ (A p)
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi,Finset.sum_insert hi,←ih]
        exact add_smul (f i) (∑ j ∈ s, f j) (A p)
    simp only [Complex.ofReal_sum,heq,m]
  · have hA : A p = 0 := by
      unfold A retainedAction tubeWeightedAction
      rw [hz _ (lt_of_not_ge ht),Complex.ofReal_zero]
      exact zero_smul ℂ (tubeWeight e R⁻¹ p.1 p.2 R j •
        globalShearFamily 4 e (inv_pos.mpr (zero_lt_one.trans_le hR)) p)
    have hsm (x : ℂ) : x • (0:PhysOp 4) = 0 := by
      apply ContinuousLinearMap.ext
      intro f
      simp
    simp only [hA,hsm,Finset.sum_const_zero]

#print axioms retained_wide_swap
#print axioms retained_wide_integral
end Wigner.Opposing.Tube
