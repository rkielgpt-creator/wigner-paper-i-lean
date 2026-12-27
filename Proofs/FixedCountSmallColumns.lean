module
public import FixedCountPiece

@[expose] public section

/-! # The small-column branch of the signed box estimate -/
noncomputable section
namespace Flandrin.FixedCount.Oscillation
open MeasureTheory Set WignerPaperIFixedEuler Augmented Oscillator Radial

variable {ρ : Type*} [Fintype ρ] {m : ℕ}

theorem scalar_box_continuous (T : Fin (m+1) → Fin (m+1) → Fin (m+1) → ℝ)
    (energy : ρ → ℝ) (b : ρ → Vec (m+1)) (θ : Vec (m+1))
    {l u : Vec (m+1)} (hx : ∀ t ∈ Icc l u, ∀ k, |t k| ∈ Icc (1:ℝ) 2) :
    ContinuousOn (scalar (rescaledCubic T) b energy θ) (Icc l u) :=
  scalar_continuousOn (by unfold rescaledCubic;fun_prop) b energy θ
    (fun t ht k => abs_pos.mp (zero_lt_one.trans_le (hx t ht k).1))

theorem slice_bound (T : Fin (m+1) → Fin (m+1) → Fin (m+1) → ℝ)
    (energy : ρ → ℝ) (b : ρ → Vec (m+1)) (θ : Vec (m+1)) (j : Fin (m+1))
    {R h : ℝ} (hR : 0 < R) (hE : ∀ i, 1 ≤ energy i) (hb : ∀ i k, 0 ≤ b i k)
    (hs : ∀ k, columnSq b k ≤ (Real.exp h)^2) (htau : 0 ≤ T j j j)
    (hcol : cubicWeight energy b (T j j j) j = R^3) (M : Mesh (m+1) R h)
    {l u : Vec (m+1)} (hlu : l ≤ u) (hl : ∀ k, u k-l k ≤ 1)
    (hx : ∀ t ∈ Icc l u, ∀ k, |t k| ∈ Icc (1:ℝ) 2)
    (w : Vec m) (hw : w ∈ Icc (omitAt j l) (omitAt j u)) :
    ‖∫ x in Icc (l j) (u j), scalar (rescaledCubic T) b energy θ (slice j x w)‖ ≤
    Real.exp (-h) + ∫ x in Icc (l j) (u j),
      errorTerm (exceptional T energy b j R h (cutoff h)) h (slice j x w) := by
  let s := exceptional T energy b j R h (cutoff h)
  have ht : MapsTo (fun x => slice j x w) (Icc (l j) (u j)) (Icc l u) :=
    fun _ hv => (slice_mem _ _ _ _ _).mpr ⟨hv,hw⟩
  have hf : IntegrableOn (fun x => scalar (rescaledCubic T) b energy θ (slice j x w))
      (Icc (l j) (u j)) :=
    ((scalar_box_continuous T energy b θ hx).comp (slice_continuous j w).continuousOn
      ht).integrableOn_compact isCompact_Icc
  have hg : IntegrableOn (fun x => errorTerm s h (slice j x w)) (Icc (l j) (u j)) := by
    have he : (fun x => errorTerm s h (slice j x w)) =
        errorTerm ((fun x => slice j x w) ⁻¹' s) h := by
      funext x
      by_cases hv : slice j x w ∈ s
      · rw [errorTerm,errorTerm,Set.indicator_of_mem hv,Set.indicator_of_mem
          (show x ∈ (fun y => slice j y w) ⁻¹' s from hv)]
      · rw [errorTerm,errorTerm,Set.indicator_of_notMem hv,Set.indicator_of_notMem
          (show x ∉ (fun y => slice j y w) ⁻¹' s from hv)]
    rw [he]
    exact error_integrable ((exceptional_measurable _ _ _ _ _ _ _).preimage
      (slice_continuous j w).measurable) _ isCompact_Icc.measure_lt_top.ne
  have hL := M.hL
  refine (partition (hlu j) hf hg M.hd (C := 22/M.L) (by positivity) ?_
    M.N ((hl j).trans M.cover)).trans (add_le_add_left M.cost _)
  intro a c ha hac hc hd
  have hi := Icc_subset_Icc ha hc
  exact piece_bound T energy b θ j w hR hE hb hs htau hcol M hac hd
    (fun _ hp => hx _ (ht (hi hp)))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hac).mpr (hf.mono_set hi))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hac).mpr (hg.mono_set hi))

theorem box_small_columns (T : Fin (m+1) → Fin (m+1) → Fin (m+1) → ℝ)
    (energy : ρ → ℝ) (b : ρ → Vec (m+1)) (θ : Vec (m+1)) (j : Fin (m+1))
    {R h : ℝ} (hR : 0 < R) (he : Real.log R = h^5-1)
    (hh : threshold ≤ h) (hm : (m:ℝ)+1 ≤ h)
    (hE : ∀ i, 1 ≤ energy i) (hb : ∀ i k, 0 ≤ b i k)
    (hs : ∀ k, columnSq b k ≤ (Real.exp h)^2) (htau : 0 ≤ T j j j)
    (hcol : cubicWeight energy b (T j j j) j = R^3)
    {l u : Vec (m+1)} (hl : ∀ k, u k-l k ≤ 1)
    (hx : ∀ t ∈ Icc l u, ∀ k, |t k| ∈ Icc (1:ℝ) 2) :
    ‖∫ t in Icc l u, scalar (rescaledCubic T) b energy θ t‖ ≤ 3 * Real.exp (-h) := by
  by_cases hlu : l ≤ u
  · obtain ⟨M⟩ := mesh_exists (m := m+1) hh (by simpa) hR he
    have hy := exceptional_bound T energy b j (threshold_ge.trans hh)
      (by simpa) hE hb htau hR hcol
    have hm' := exceptional_measurable T energy b j R h (cutoff h)
    have hf := (scalar_box_continuous T energy b θ hx).integrableOn_compact
      (μ := volume) isCompact_Icc
    have hg := error_integrable hm' h (μ := volume) (D := Icc l u) isCompact_Icc.measure_lt_top.ne
    refine (slice_error j hf hg hl (Real.exp_pos _).le
      (slice_bound T energy b θ j hR hE hb hs htau hcol M hlu hl hx)).trans ?_
    linarith only [error_integral hm' inter_subset_left hy hl]
  · rw [Icc_eq_empty hlu,setIntegral_empty,norm_zero];positivity

#print axioms box_small_columns
end Flandrin.FixedCount.Oscillation
