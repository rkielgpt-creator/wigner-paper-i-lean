module
public import OpposingCompCaseMiddle

@[expose] public section

/-! Additivity on a partition of the actual bands and removal of
the tiny projection on the simultaneous localization range. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low.Comparable
open MeasureTheory Real Set Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell Flandrin.OpposingCutoff
open scoped ContDiff Interval Topology ComplexConjugate InnerProductSpace

variable {a b c d C D M e a₁ c₁ L c₀ K τ : ℝ} {j : ℕ}
variable {G : Params → ℕ → ℝ → ℝ → ℂ} {H : VAmplitude} {χ ψ ψE : ℝ → ℝ}
variable {J T : Finset Triple} {I : Finset ℤ}

variable {w u : ℕ}

def combinedCost (w u : ℕ) (C D E : ℝ) :=
  compactCost w u C + (massCost w C + (tinyCost w C D +
    (compactCost w u C + (compactCost w u C + E))))

theorem combinedCost_nonneg (w u : ℕ) (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E) :
    0 ≤ combinedCost w u C D E := by
  have hg := gainCost_pos
  have hg' := gridCost_pos
  have hr := rootCost_pos
  have ht := tailCost_nonneg
  unfold combinedCost compactCost massCost tinyCost overlapFactor
  positivity

theorem case_total (hh : ChartMask a b c d (actualChart H)) (hM : 0 < M)
    (hw : CaseWidths a b K t τ w u) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (h : CaseBounds (actualBand e a₁ c₁ L c₀ j χ ψ ψE H) M I J K t τ C D E) :
    BandSquare (actualBand e a₁ c₁ L c₀ j χ ψ ψE H) M I J (combinedCost w u C D E) := by
  let P := fun p : Triple => a ≤ dyadic p.2.2
  let Q := fun p : Triple => (dyadicParams M p).M ≤ 1
  let R := fun p : Triple => dyadic p.2.2 ≤ t*dyadic p.1
  let F := J.filter (fun p => ¬ P p)
  let S := F.filter (fun p => ¬ Q p)
  have hF : F ⊆ J := Finset.filter_subset _ _
  have hS : S ⊆ F := Finset.filter_subset _ _
  unfold combinedCost
  refine band_square_merge P ?_ (band_square_merge Q ?_ (band_square_merge R ?_ ?_))
  · have h' := h.restrict (Finset.filter_subset P J)
    refine gain_rho_fixed hh hM hw.positive (hw.wider (by norm_num)) hC h'.time
      hw.positive hw.large ?_ h'.gain
    intro p hp
    exact ⟨(Finset.mem_filter.mp hp).2,h'.radius p hp⟩
  · have h' := h.restrict ((Finset.filter_subset Q F).trans hF)
    exact gain_small_mass hh hM hw.positive hw.width hC h'.time
      (fun p hp => (Finset.mem_filter.mp hp).2) h'.gain
  · have h' := h.restrict ((Finset.filter_subset R S).trans (hS.trans hF))
    refine gain_small_ratio hh hM hw.positive (hw.wider (by norm_num)) hC hD h'.time
      ?_ h'.gain (h'.detuning _ (Finset.Subset.refl _) (fun p hp => (Finset.mem_filter.mp hp).2))
    intro p hp
    have h₁ : R p := (Finset.mem_filter.mp hp).2
    exact h₁.trans (mul_le_of_le_one_left (dyadic_pos _).le hw.small_le)
  · have h' := h.restrict ((Finset.filter_subset (fun p => ¬ R p) S).trans (hS.trans hF))
    refine case_middle hh hM hw hC h' ?_
    intro p hp
    obtain ⟨hp,hR⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp,hQ⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp,hP⟩ := Finset.mem_filter.mp hp
    exact ⟨le_of_not_ge hP,le_of_not_ge hQ,le_of_not_ge hR⟩

end Flandrin.OpposingTemporal.Stationary.Low.Comparable
