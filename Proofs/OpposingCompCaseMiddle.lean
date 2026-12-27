module
public import OpposingCompCaseBounds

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

theorem CaseWidths.wider (h : CaseWidths a b K t τ w u) {x : ℝ} (hx : 2 ≤ x) :
    b ≤ a*x^w := h.width.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) hx w) h.positive.le)

theorem case_middle (hh : ChartMask a b c d (actualChart H)) (hM : 0 < M)
    (hw : CaseWidths a b K t τ w u) (hC : 0 ≤ C)
    (h : CaseBounds (actualBand e a₁ c₁ L c₀ j χ ψ ψE H) M I J K t τ C D E)
    (hs : ∀ p ∈ J, dyadic p.2.2 ≤ a ∧ 1 ≤ (dyadicParams M p).M ∧
      t*dyadic p.1 ≤ dyadic p.2.2) :
    BandSquare (actualBand e a₁ c₁ L c₀ j χ ψ ψE H) M I J
      (compactCost w u C + (compactCost w u C + E)) := by
  let P := fun p : Triple => τ*dyadic p.2.2 ≤ dyadic p.1
  let Q := fun p : Triple => τ*dyadic p.2.2 ≤ 2*dyadic p.2.1
  let F := J.filter (fun p => ¬ P p)
  let R := F.filter (fun p => ¬ Q p)
  have hF : F ⊆ J := Finset.filter_subset _ _
  have hR : R ⊆ F := Finset.filter_subset _ _
  refine band_square_merge P ?_ (band_square_merge Q ?_ ?_)
  · have h' := h.restrict (Finset.filter_subset P J)
    refine gain_rho_ratio hh hM hw.positive (hw.wider (by norm_num)) hC h'.time
      hw.small hw.upper ?_ h'.gain
    intro p hp
    obtain ⟨hp,hp'⟩ := Finset.mem_filter.mp hp
    refine ⟨(le_div_iff₀ (dyadic_pos _)).mpr (hs p hp).2.2,?_⟩
    rw [div_le_div_iff₀ (dyadic_pos _) hw.double,one_mul,mul_comm]
    exact hp'
  · have h' := h.restrict ((Finset.filter_subset Q F).trans hF)
    refine gain_eta_ratio hh hM hw.positive hw.width hC h'.time
      (half_pos hw.double) hw.lower ?_ h'.gain
    intro p hp
    obtain ⟨hp,hp'⟩ := Finset.mem_filter.mp hp
    refine ⟨(le_div_iff₀ (dyadic_pos _)).mpr ?_,(div_le_iff₀ (dyadic_pos _)).mpr
      (h.ratio p (hF hp))⟩
    unfold Q at hp'
    linarith
  · refine simultaneous_truncate hh hM ?_ (h.double R (hR.trans hF) ?_)
    · intro p hp
      have h₀ := hF (hR hp)
      exact ⟨(hs p h₀).1,h.radius p h₀,(hs p h₀).2.1⟩
    intro p hp
    obtain ⟨h',hQ⟩ := Finset.mem_filter.mp hp
    obtain ⟨h'',hP⟩ := Finset.mem_filter.mp h'
    exact ⟨(hs p h'').2.1,le_of_not_ge hP,le_of_not_ge hQ⟩

end Flandrin.OpposingTemporal.Stationary.Low.Comparable
