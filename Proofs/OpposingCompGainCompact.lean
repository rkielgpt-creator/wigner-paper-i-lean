module
public import OpposingCompGainMass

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

theorem gain_compact_group (hh : ChartMask a b c d (actualChart H)) (hM : 0 < M)
    {g : Triple → ℤ} {S : ℤ → ℝ} (ha : 0 < a) (ht : 1 < t) (hw : b ≤ a*t^w)
    (hS : ∀ k, 0 < S k)
    (hs : ∀ p ∈ J, inputScale (dyadicParams M p) = S (g p)*t^p.1)
    (hC : 0 ≤ C) (hi : ∀ p ∈ J, p.1 ∈ I)
    (hinj : ∀ p ∈ J, ∀ q ∈ J, p.1 = q.1 → waveIndex p = waveIndex q → g p = g q → p = q)
    (hℓ : ∀ n ∈ J.image waveIndex, ((J.filter (fun p => waveIndex p = n)).image g).card ≤ u+1)
    (hb : GainEstimate (actualBand e a₁ c₁ L c₀ j χ ψ ψE H) M J C) :
    BandSquare (actualBand e a₁ c₁ L c₀ j χ ψ ψE H) M I J
      (C*gainCost*((u:ℝ)+1)*overlapFactor w) := by
  refine gain_family (g:=g) (S:=S) (W:=fun _ => 1) (V:=fun n => gain n) hh
    hM ha ht hw hS hs hC hi hinj (fun _ => zero_le_one) (by positivity) ?_
    (fun n hn κ hk => gain_nonneg (n:=(n:ℝ)) (by exact_mod_cast (show 0 < n by omega)) hk)
    gainCost_pos.le (fun n hn => gain_sum (n:=(n:ℝ)) (by exact_mod_cast (show 0 < n by omega)) hM _) ?_
  · intro n hn
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast hℓ n hn
  · intro p hp n hn
    refine (hb p hp n hn).mono ?_
    have hk : 0 < (dyadicParams M p).kappa := by
      rw [kappa_grid]; exact mul_pos hM (dyadic_pos _)
    exact mul_le_mul_of_nonneg_left (min_le_left _ _)
      (mul_nonneg hC (gain_nonneg (by exact_mod_cast (show 0 < n by omega)) hk))

theorem gain_eta_ratio (hh : ChartMask a b c d (actualChart H)) (hM : 0 < M)
    (ha : 0 < a) (hw : b ≤ a*2^w) (hC : 0 ≤ C) (hi : ∀ p ∈ J, p.1 ∈ I)
    (hX : 0 < X) (hY : Y ≤ X*2^u)
    (h : ∀ p ∈ J, dyadic p.2.1 / dyadic p.2.2 ∈ Icc X Y)
    (hb : GainEstimate (actualBand e a₁ c₁ L c₀ j χ ψ ψE H) M J C) :
    BandSquare (actualBand e a₁ c₁ L c₀ j χ ψ ψE H) M I J
      (C*gainCost*((u:ℝ)+1)*overlapFactor w) := by
  refine gain_compact_group (g:=mIndex) (S:=fun k => M*dyadic k) hh hM ha
    (by norm_num : (1:ℝ) < 2) hw (fun k => mul_pos hM (dyadic_pos _))
    (fun p _ => input_grid M p) hC hi (fun p _ q _ => gain_injective_m p q) ?_ hb
  intro n _
  refine dyadic_interval_count (X:=dyadic n) hX one_pos (by norm_num : (1:ℝ) < 2) hY _ ?_
  intro k hk
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨hp,hn⟩ := Finset.mem_filter.mp hp
  rw [← hn,one_mul]
  convert h p hp using 1
  simp only [dyadic,waveIndex,mIndex,two_mul,zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
  field_simp

end Flandrin.OpposingTemporal.Stationary.Low.Comparable
