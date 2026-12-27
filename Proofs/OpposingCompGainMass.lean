module
public import OpposingCompGainFamily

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

def GainEstimate (G : Params → ℕ → ℝ → ℝ → ℂ) (M : ℝ) (J : Finset Triple) (C : ℝ) : Prop :=
  ∀ p ∈ J, ∀ n : ℕ, 1 ≤ n →
    WholeBound (G (dyadicParams M p) n) (C * gain n (dyadicParams M p).kappa *
      min 1 (√((dyadicParams M p).M)))

theorem gain_injective_m (p q : Triple) (hi : p.1 = q.1)
    (hw : waveIndex p = waveIndex q) (hm : mIndex p = mIndex q) : p = q := by
  rcases p with ⟨i,k,l⟩
  rcases q with ⟨i',k',l'⟩
  simp only [Prod.mk.injEq,waveIndex,mIndex] at hi hw hm ⊢
  omega

theorem mass_root_sum (hM : 0 < M) (I : Finset ℤ) (hm : ∀ j ∈ I, M*dyadic j ≤ 1) :
    ∑ j ∈ I, √(M*dyadic j) ≤ 2*gridCost := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (grid_small M I hm) (by norm_num : (0:ℝ) ≤ 2))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hp := mul_pos hM (dyadic_pos j)
  rw [detuneWeight,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (hm j hj) (sqrt_nonneg (M*dyadic j))]

theorem gain_small_mass (hh : ChartMask a b c d (actualChart H)) (hM : 0 < M)
    (ha : 0 < a) (hw : b ≤ a*2^w) (hC : 0 ≤ C) (hi : ∀ p ∈ J, p.1 ∈ I)
    (hm : ∀ p ∈ J, (dyadicParams M p).M ≤ 1)
    (hb : GainEstimate (actualBand e a₁ c₁ L c₀ j χ ψ ψE H) M J C) :
    BandSquare (actualBand e a₁ c₁ L c₀ j χ ψ ψE H) M I J
      (C*gainCost*(2*gridCost)*overlapFactor w) := by
  refine gain_family (g:=mIndex) (S:=fun k => M*dyadic k) (W:=fun k => √(M*dyadic k))
    (V:=fun n => gain n) hh hM ha (by norm_num : (1:ℝ) < 2) hw
    (fun k => mul_pos hM (dyadic_pos k)) (fun p _ => input_grid M p) hC hi
    (fun p _ q _ => gain_injective_m p q) (fun _ => sqrt_nonneg _)
    (mul_nonneg (by norm_num) gridCost_pos.le) ?_
    (fun n hn κ hk => gain_nonneg (n:=(n:ℝ)) (by exact_mod_cast (show 0 < n by omega)) hk)
    gainCost_pos.le (fun n hn => gain_sum (n:=(n:ℝ)) (by exact_mod_cast (show 0 < n by omega)) hM _) ?_
  · intro n _
    apply mass_root_sum hM
    intro i hi
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
    rw [← m_grid]
    exact hm p (Finset.mem_filter.mp hp).1
  · intro p hp n hn
    refine (hb p hp n hn).mono ?_
    have hk : 0 < (dyadicParams M p).kappa := by
      rw [kappa_grid]; exact mul_pos hM (dyadic_pos _)
    rw [← m_grid]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _)
      (mul_nonneg hC (gain_nonneg (by exact_mod_cast (show 0 < n by omega)) hk))

end Flandrin.OpposingTemporal.Stationary.Low.Comparable
