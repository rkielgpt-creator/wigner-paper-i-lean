module
public import OpposingCompGainWindow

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

abbrev BandSquare (G : Params → ℕ → ℝ → ℝ → ℂ) (M : ℝ) (I : Finset ℤ) (J : Finset Triple) :=
  SquarePair I (fun i ℓ v f => scalarFiberPair G M J i (ℓ+1) v (tinyUpper M i f))

theorem gain_family (hh : ChartMask a b c d (actualChart H)) (hM : 0 < M)
    {g : Triple → ℤ} {W : ℤ → ℝ} {t : ℝ} {S : ℤ → ℝ}
    (ha : 0 < a) (ht : 1 < t) (hw : b ≤ a*t^w) (hS : ∀ k, 0 < S k)
    (hs : ∀ p ∈ J, inputScale (dyadicParams M p) = S (g p)*t^p.1)
    (hC : 0 ≤ C) (hi : ∀ p ∈ J, p.1 ∈ I)
    (hinj : ∀ p ∈ J, ∀ q ∈ J, p.1 = q.1 → waveIndex p = waveIndex q → g p = g q → p = q)
    (hW : ∀ j, 0 ≤ W j) (hD : 0 ≤ D)
    (hℓ : ∀ n ∈ J.image waveIndex,
      ∑ j ∈ (J.filter (fun p => waveIndex p = n)).image g, W j ≤ D)
    {V : ℕ → ℝ → ℝ} (hV : ∀ n : ℕ, 1 ≤ n → ∀ κ, 0 < κ → 0 ≤ V n κ)
    (hE : 0 ≤ E) (he : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ J.image waveIndex, V n (M*dyadic k) ≤ E)
    (hb : ∀ p ∈ J, ∀ n : ℕ, 1 ≤ n →
      WholeBound (actualBand e a₁ c₁ L c₀ j χ ψ ψE H (dyadicParams M p) n)
        (C * V n (dyadicParams M p).kappa * W (g p))) :
    BandSquare (actualBand e a₁ c₁ L c₀ j χ ψ ψE H) M I J (C*E*D*overlapFactor w) := by
  let P := fun k (i : ℤ) => posOp (energyWindow a b (S k*t^i))
  have hp (k) : Bessel (P k) (overlapFactor w) :=
    (energyWindow_overlap ha (hS k) ht hw).analysis (LinearIsometryEquiv.refl ℂ (Data ℝ))
  have hn := (hp 0).nonneg
  refine ⟨by positivity,?_⟩
  intro ℓ v f
  let G := actualBand e a₁ c₁ L c₀ j χ ψ ψE H
  let F := fun p : Triple => scalarBandPair G (dyadicParams M p) ℓ (v p.1) (tinyUpper M p.1 f)
  have hsum : ∑ i ∈ I, scalarFiberPair G M J i (ℓ+1) (v i) (tinyUpper M i f) =
      ∑ p ∈ J, F p := by
    rw [← Finset.sum_fiberwise_of_maps_to hi]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro p hp'
    rw [← (Finset.mem_filter.mp hp').2]
    rfl
  rw [hsum]
  have hl : 1 ≤ ℓ+1 := by omega
  refine gain_group (g:=g) hp hC hi hinj hW hD hℓ
    (H:=fun i => V (ℓ+1) (M*dyadic i))
    (fun i => hV _ hl _ (mul_pos hM (dyadic_pos _))) (he _ hl) v f ?_
  intro p h
  have hκ : 0 < (dyadicParams M p).kappa := by rw [kappa_grid]; exact mul_pos hM (dyadic_pos _)
  have hx := actual_whole_window hh hM p (mul_nonneg (mul_nonneg hC (hV _ hl _ hκ)) (hW _))
    (hb p h _ hl) (v p.1) f
  rw [kappa_grid,hs p h] at hx
  exact hx

end Flandrin.OpposingTemporal.Stationary.Low.Comparable
