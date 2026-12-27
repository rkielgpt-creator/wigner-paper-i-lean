module
public import OpposingCompErrorRow
public import OpposingLowBandWindow

@[expose] public section

/-! The shell index can be chosen separately in each part of the
low sum. The harmonic gain is summed over κ after this index. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low.Comparable
open MeasureTheory Real Set Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell Flandrin.OpposingCutoff
open scoped ContDiff Interval Topology ComplexConjugate InnerProductSpace

variable {C D B E : ℝ} {J : Finset Triple} {I : Finset ℤ} {F : Triple → ℂ}

theorem gain_slice {P : ℤ → Operator ℝ} (hp : Bessel P B)
    (hC : 0 ≤ C) (hi : ∀ p ∈ J, p.1 ∈ I) (hinj : InjOn Prod.fst (J:Set Triple))
    (v : ℤ → positiveEnergy) (f : positiveEnergy)
    (hF : ∀ p ∈ J, ‖F p‖ ≤ C*(‖v p.1‖ * ‖P p.1 (f:Data ℝ)‖)) :
    ‖∑ p ∈ J, F p‖ ≤ C*B*(√(∑ i ∈ I, ‖v i‖^2) * ‖f‖) := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hF).trans ?_)
  rw [← Finset.mul_sum]
  have ht : J.image Prod.fst ⊆ I := Finset.image_subset_iff.mpr hi
  have hh := Finset.sum_le_sum_of_subset_of_nonneg
    (f:=fun i => ‖v i‖ * ‖P i (f:Data ℝ)‖) ht (fun _ _ _ => by positivity)
  rw [Finset.sum_image hinj] at hh
  refine (mul_le_mul_of_nonneg_left (hh.trans
    ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans
      (mul_le_mul_of_nonneg_left (hp.root I (f:Data ℝ)) (sqrt_nonneg _)))) hC).trans_eq ?_
  change C*(√(∑ i ∈ I, ‖v i‖^2)*(B*‖f‖)) = _
  ring

theorem gain_group {P : ℤ → ℤ → Operator ℝ} {g : Triple → ℤ} {L : ℤ → ℝ}
    (hp : ∀ j, Bessel (P j) B) (hC : 0 ≤ C) (hi : ∀ p ∈ J, p.1 ∈ I)
    (hinj : ∀ p ∈ J, ∀ q ∈ J, p.1 = q.1 → waveIndex p = waveIndex q → g p = g q → p = q)
    (hL : ∀ j, 0 ≤ L j) (hD : 0 ≤ D)
    (hℓ : ∀ n ∈ J.image waveIndex,
      ∑ j ∈ (J.filter (fun p => waveIndex p = n)).image g, L j ≤ D)
    {H : ℤ → ℝ} (hH : ∀ n, 0 ≤ H n) (he : ∑ n ∈ J.image waveIndex, H n ≤ E)
    (v : ℤ → positiveEnergy) (f : positiveEnergy)
    (hF : ∀ p ∈ J, ‖F p‖ ≤ C * H (waveIndex p) * L (g p) *
      (‖v p.1‖ * ‖P (g p) p.1 (f:Data ℝ)‖)) :
    ‖∑ p ∈ J, F p‖ ≤ C*E*D*B*(√(∑ i ∈ I, ‖v i‖^2) * ‖f‖) := by
  have hB := (hp 0).nonneg
  let X := √(∑ i ∈ I, ‖v i‖^2) * ‖f‖
  have hX : 0 ≤ X := by unfold X; positivity
  refine (sum_group_bounds J waveIndex F H (M:=C*D*B*X) (by positivity) he ?_).trans_eq ?_
  swap
  · unfold X; ring
  intro n hn
  have hn' := hH n
  refine (sum_group_bounds _ g F L (M:=C*H n*B*X) (by positivity) (hℓ n hn) ?_).trans_eq
    (by ring)
  intro j _
  have hj := hL j
  refine (gain_slice (hp j) (C:=C*H n*L j) (by positivity) ?_ ?_ v f ?_).trans_eq
    (by unfold X; ring)
  · intro p h
    exact hi p (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
  · intro p h q k h₁
    obtain ⟨hp,hp'⟩ := Finset.mem_filter.mp h
    obtain ⟨hq,hq'⟩ := Finset.mem_filter.mp k
    obtain ⟨hp,hp''⟩ := Finset.mem_filter.mp hp
    obtain ⟨hq,hq''⟩ := Finset.mem_filter.mp hq
    exact hinj p hp q hq h₁ (hp''.trans hq''.symm) (hp'.trans hq'.symm)
  · intro p hp
    obtain ⟨hp,hj⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp,hn⟩ := Finset.mem_filter.mp hp
    rw [← hn,← hj]
    exact hF p hp

end Flandrin.OpposingTemporal.Stationary.Low.Comparable
