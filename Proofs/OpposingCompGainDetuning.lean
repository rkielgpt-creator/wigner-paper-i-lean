module
public import OpposingCompGainTiny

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


def RatioEstimate (G : Params → ℕ → ℝ → ℝ → ℂ) (M : ℝ) (J : Finset Triple) (C : ℝ) : Prop :=
  ∀ p ∈ J, ∀ n : ℕ, 1 ≤ n →
    WholeBound (G (dyadicParams M p) n)
      (C * (dyadic p.2.2/dyadic p.1) / (dyadicParams M p).kappa)

theorem whole_min {F : ℝ → ℝ → ℂ} {X Y : ℝ}
    (h : WholeBound F X) (h' : WholeBound F Y) : WholeBound F (min X Y) := by
  rcases le_total X Y with hx|hx
  · rwa [min_eq_left hx]
  · rwa [min_eq_right hx]

theorem gain_and_detuning (hM : 0 < M) (hC : 0 ≤ C) (hR : 0 ≤ D)
    (hr : ∀ p ∈ J, dyadic p.2.2 ≤ dyadic p.1)
    (hb : GainEstimate G M J C) (hd : RatioEstimate G M J D) (p) (hp : p ∈ J)
    (n : ℕ) (hn : 1 ≤ n) :
    WholeBound (G (dyadicParams M p) n)
      ((C+D) * √(gain n (dyadicParams M p).kappa) * tail (relativeIndex p)) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hk : 0 < (dyadicParams M p).kappa := by
    rw [kappa_grid]; exact mul_pos hM (dyadic_pos _)
  have hz := div_nonneg (dyadic_pos p.2.2).le (dyadic_pos p.1).le
  have hg := gain_nonneg (zero_lt_one.trans_le hn') hk
  rw [relative_tail (hr p hp),mul_assoc]
  refine (whole_min (hb p hp n hn) (hd p hp n hn)).mono
    (le_trans ?_ (mul_le_mul_of_nonneg_left (gain_interpolate hn' hk hz) (by positivity)))
  rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ C+D)]
  apply min_le_min
  · exact (mul_le_of_le_one_right (mul_nonneg hC hg) (min_le_left _ _)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hR) hg)
  · rw [← mul_div_assoc (C+D)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) hz) hk.le

theorem gain_small_ratio (hh : ChartMask a b c d (actualChart H)) (hM : 0 < M)
    (ha : 0 < a) (hw : b ≤ a*16^w) (hC : 0 ≤ C) (hD : 0 ≤ D) (hi : ∀ p ∈ J, p.1 ∈ I)
    (hr : ∀ p ∈ J, dyadic p.2.2 ≤ dyadic p.1)
    (hb : GainEstimate (actualBand e a₁ c₁ L c₀ j χ ψ ψE H) M J C)
    (hd : RatioEstimate (actualBand e a₁ c₁ L c₀ j χ ψ ψE H) M J D) :
    BandSquare (actualBand e a₁ c₁ L c₀ j χ ψ ψE H) M I J
      ((C+D)*rootCost*tailCost*overlapFactor w) := by
  refine gain_family (g:=relativeIndex) (S:=fun k => M*(dyadic k)^2) (W:=tail)
    (V:=fun n κ => √(gain n κ)) hh hM ha (by norm_num : (1:ℝ) < 16) hw
    (fun k => mul_pos hM (pow_pos (dyadic_pos _) _)) (fun p _ => relative_input_scale M p)
    (add_nonneg hC hD) hi (fun p _ q _ => relative_inj p q) (fun k => (tail_pos k).le)
    tailCost_nonneg (fun _ _ => tail_sum _) (fun _ _ _ _ => sqrt_nonneg _)
    rootCost_pos.le (fun n hn => root_sum (n:=(n:ℝ)) (by exact_mod_cast (show 0 < n by omega)) hM _)
    (gain_and_detuning hM hC hD hr hb hd)

end Flandrin.OpposingTemporal.Stationary.Low.Comparable
