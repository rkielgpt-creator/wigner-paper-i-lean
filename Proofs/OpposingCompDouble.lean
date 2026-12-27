module
public import OpposingCompWindows

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low.Comparable
open MeasureTheory Real Set Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell Flandrin.OpposingCutoff
open scoped ContDiff Interval Topology ComplexConjugate InnerProductSpace

open Flandrin.OpposingGlobal

variable {M C x y z : ℝ} {T : Finset Triple}
def waveIndex (p : Triple) := p.1+p.2.1+p.2.2

theorem kappa_grid (M : ℝ) (p : Triple) :
    (dyadicParams M p).kappa = M * dyadic (waveIndex p) := by
  simp only [Params.kappa,Params.lambda,dyadicParams,dyadic,waveIndex,
    zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
  ring

theorem one_row (hM : 0 < M) (hC : 0 ≤ C) {n : ℝ} (hn : 0 < n)
    (i : ℤ) (w : ℤ → ℝ) (hw : ∀ j, 0 ≤ w j) (F : Triple → ℂ)
    (hh : ∀ p ∈ T, p.1 = i → ‖F p‖ ≤ C * gain n (dyadicParams M p).kappa * w p.2.2) :
    ‖∑ p ∈ T with p.1 = i, F p‖ ≤ C*gainCost*(∑ j ∈ T.image (fun p => p.2.2), w j) := by
  let J := T.image (fun p => p.2.2)
  let K := T.image waveIndex
  let A (r : ℤ × ℤ) := C*gain n (M*dyadic r.2)*w r.1
  have hi : ∑ p ∈ T with p.1 = i, ‖F p‖ ≤ ∑ r ∈ J ×ˢ K, A r := by
    refine Finset.sum_le_sum_of_injOn (fun p => (p.2.2,waveIndex p)) ?_ ?_ ?_ ?_
    · rintro ⟨i₁,k₁,j₁⟩ h₁ ⟨i₂,k₂,j₂⟩ h₂ he
      have a := (Finset.mem_filter.mp h₁).2
      have b := (Finset.mem_filter.mp h₂).2
      simp only [waveIndex,Prod.mk.injEq] at he a b ⊢
      omega
    · intro r hr
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hr
      have ht := (Finset.mem_filter.mp hp).1
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ht,Finset.mem_image_of_mem _ ht⟩
    · intro p hp
      rw [Finset.mem_filter] at hp
      simpa only [kappa_grid,A] using hh p hp.1 hp.2
    · intro r _ _
      exact mul_nonneg (mul_nonneg hC (gain_nonneg hn (mul_pos hM (dyadic_pos _)))) (hw _)
  refine (norm_sum_le _ _).trans (hi.trans ?_)
  rw [Finset.sum_product,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  simp only [A,← Finset.sum_mul,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (gain_sum hn hM K) hC) (hw j)

def orderPair (T : Finset Triple)
    (A : Triple → ℕ → positiveEnergy → positiveEnergy → ℂ)
    (i : ℤ) (ℓ : ℕ) (v f : positiveEnergy) :=
  ∑ p ∈ T with p.1 = i, A p (ℓ+1) v f

/-- The input frequency cut acts first, then the input position cut.
The output test can vary freely with q. -/
theorem ordered_square (hM : 0 < M) (hC : 0 ≤ C)
    {D : ℤ → Operator ℝ} {P : ℤ → ℤ → Operator ℝ} {B : ℕ → ℤ → Operator ℝ}
    (hd : Bessel D x) (hp : ∀ j, Bessel (P j) y) (hb : ∀ n, Bessel (B n) z)
    (I : Finset ℤ) {A : Triple → ℕ → positiveEnergy → positiveEnergy → ℂ}
    (h : ∀ p ∈ T, ∀ (n : ℕ), 1 ≤ n → ∀ (v f : positiveEnergy),
      ‖A p n v f‖ ≤ C * gain n (dyadicParams M p).kappa *
        (‖D p.2.2 (v:Data ℝ)‖ * ‖P p.2.2 p.1 (B n p.2.2 (f:Data ℝ))‖)) :
    SquarePair I (orderPair T A) (C*gainCost*(x*y*z)) := by
  have hs := gainCost_pos.le
  have hu := mul_nonneg hC hs
  refine ⟨mul_nonneg hu (mul_nonneg (mul_nonneg hd.nonneg (hp 0).nonneg) (hb 0).nonneg),?_⟩
  intro ℓ v f
  let J := T.image (fun p => p.2.2)
  let n := ℓ+1
  have h₁ : 1 ≤ n := by unfold n; omega
  have h₂ : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from h₁)
  have hq := double_weight I J hd hp (hb n) (fun i => (v i : Data ℝ)) (f:Data ℝ)
  rw [mul_assoc (C*gainCost)]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hq hu))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  refine one_row hM hC h₂ i _ (fun _ => by positivity) (fun p => A p n (v i) f) ?_
  intro p hp hi
  simpa only [hi] using h p hp n h₁ (v i) f

theorem radial_square {a b c d : ℝ} {w : ℕ} (hM : 0 < M) (hC : 0 ≤ C)
    (ha : 0 < a) (hw : b ≤ a*4^w) (hc : 0 < c) (ht : d ≤ c*4^w)
    {B : ℕ → ℤ → Operator ℝ} (hb : ∀ n, Bessel (B n) z)
    (I : Finset ℤ) {A : Triple → ℕ → positiveEnergy → positiveEnergy → ℂ}
    (h : ∀ p ∈ T, ∀ (n : ℕ), 1 ≤ n → ∀ (v f : positiveEnergy),
      ‖A p n v f‖ ≤ C * gain n (dyadicParams M p).kappa *
        (‖posOp (defect M c d p.2.2) (v:Data ℝ)‖ *
          ‖radial M a b p.2.2 p.1 (B n p.2.2 (f:Data ℝ))‖)) :
    SquarePair I (orderPair T A) (C*gainCost*(((w:ℝ)+1)*z)) := by
  have e : overlapFactor w * overlapFactor w = (w:ℝ)+1 := by
    rw [← sq,overlapFactor,sq_sqrt (by positivity)]
  rw [← e]
  exact ordered_square hM hC (defect_overlap hM hc ht) (radial_overlap hM ha hw) hb I h

end Flandrin.OpposingTemporal.Stationary.Low.Comparable

