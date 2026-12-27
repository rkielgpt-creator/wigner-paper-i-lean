module
public import OpposingCompGainCompact

@[expose] public section

/-! The shell index can be chosen separately in each part of the
low sum. The harmonic gain is summed over κ after this index. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low.Comparable
open MeasureTheory Real Set Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell Flandrin.OpposingCutoff
open scoped ContDiff Interval Topology ComplexConjugate InnerProductSpace
variable {a b c d C M e a₁ c₁ L c₀ : ℝ} {j ℓ : ℕ}
variable {G : Params → ℕ → ℝ → ℝ → ℂ} {p : Params} {H : VAmplitude} {χ ψ ψE : ℝ → ℝ}

variable {J : Finset Triple} {I : Finset ℤ} {w : ℕ} {D E : ℝ}

variable {u : ℕ} {X Y t : ℝ}

def relativeIndex (p : Triple) := p.2.2-p.1

theorem relative_index_value (p : Triple) :
    dyadic (relativeIndex p) = dyadic p.2.2 / dyadic p.1 := by
  simp only [relativeIndex,dyadic,zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0)]

theorem relative_input_scale (M : ℝ) (p : Triple) :
    inputScale (dyadicParams M p) = M*(dyadic (relativeIndex p))^2*16^p.1 := by
  have hd : dyadic p.1 ^ 4 = (16:ℝ)^p.1 := by
    rw [dyadic,← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast]
    norm_num
  have hq := dyadic_pos p.1
  rw [relative_index_value,← hd]
  simp only [inputScale,dyadicParams]
  field_simp

theorem relative_inj (p q : Triple) (hi : p.1 = q.1)
    (hw : waveIndex p = waveIndex q) (hr : relativeIndex p = relativeIndex q) : p = q := by
  rcases p with ⟨i,k,l⟩
  rcases q with ⟨i',k',l'⟩
  simp only [Prod.mk.injEq,waveIndex,relativeIndex] at hi hw hr ⊢
  omega

theorem compact_index_card (hX : 0 < X) (hY : Y ≤ X*2^u)
    (T : Finset ℤ) (h : ∀ i ∈ T, dyadic i ∈ Icc X Y) : T.card ≤ u+1 := by
  rw [← Finset.card_image_of_injective T (neg_injective (G:=ℤ))]
  refine dyadic_interval_count (X:=1) hX one_pos (by norm_num : (1:ℝ) < 2) hY _ ?_
  intro k hk
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
  simpa [one_div,zpow_neg,dyadic] using h i hi

theorem gain_rho_ratio (hh : ChartMask a b c d (actualChart H)) (hM : 0 < M)
    (ha : 0 < a) (hw : b ≤ a*16^w) (hC : 0 ≤ C) (hi : ∀ p ∈ J, p.1 ∈ I)
    (hX : 0 < X) (hY : Y ≤ X*2^u)
    (h : ∀ p ∈ J, dyadic p.2.2 / dyadic p.1 ∈ Icc X Y)
    (hb : GainEstimate (actualBand e a₁ c₁ L c₀ j χ ψ ψE H) M J C) :
    BandSquare (actualBand e a₁ c₁ L c₀ j χ ψ ψE H) M I J
      (C*gainCost*((u:ℝ)+1)*overlapFactor w) := by
  refine gain_compact_group (g:=relativeIndex) (S:=fun k => M*(dyadic k)^2) hh hM ha
    (by norm_num : (1:ℝ) < 16) hw (fun k => mul_pos hM (pow_pos (dyadic_pos _) _))
    (fun p _ => relative_input_scale M p) hC hi (fun p _ q _ => relative_inj p q) ?_ hb
  intro n _
  refine compact_index_card hX hY _ ?_
  intro k hk
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hk
  rw [relative_index_value]
  exact h p (Finset.mem_filter.mp hp).1

theorem gain_rho_fixed (hh : ChartMask a b c d (actualChart H)) (hM : 0 < M)
    (ha : 0 < a) (hw : b ≤ a*4^w) (hC : 0 ≤ C) (hi : ∀ p ∈ J, p.1 ∈ I)
    (hX : 0 < X) (hY : Y ≤ X*2^u)
    (h : ∀ p ∈ J, dyadic p.2.2 ∈ Icc X Y)
    (hb : GainEstimate (actualBand e a₁ c₁ L c₀ j χ ψ ψE H) M J C) :
    BandSquare (actualBand e a₁ c₁ L c₀ j χ ψ ψE H) M I J
      (C*gainCost*((u:ℝ)+1)*overlapFactor w) := by
  refine gain_compact_group (g:=fun p => p.2.2) (S:=fun k => M*4^k) hh hM ha
    (by norm_num : (1:ℝ) < 4) hw (fun _ => by positivity)
    (fun p _ => input_radial M p) hC hi ?_ ?_ hb
  · intro p _ q _ hi h₁ h₂
    exact relative_inj p q hi h₁ (by simp [relativeIndex,hi,h₂])
  intro n _
  refine compact_index_card hX hY _ ?_
  intro k hk
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hk
  exact h p (Finset.mem_filter.mp hp).1

end Flandrin.OpposingTemporal.Stationary.Low.Comparable
