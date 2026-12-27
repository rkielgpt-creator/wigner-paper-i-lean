module
public import OpposingLowResidualEndpoint

@[expose] public section

/-! Uniform multiplicity of the two signed dyadic selections on a
fixed time shell. The bound is independent of the finite truncation. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.InverseCutoff
open Flandrin.OpposingShell (Data dyadic dyadic_pos)
open scoped Real Interval ComplexConjugate
variable {a b c d e M : ℝ} {H : VAmplitude} {n : ℕ}

theorem dyadic_interval_count {S P X : ℝ} (ha : 0 < a) (hS : 0 < S) (hP : 1 < P)
    (hn : b ≤ a*P^n) (I : Finset ℤ) (hi : ∀ i ∈ I, X/(S*P^i) ∈ Icc a b) :
    I.card ≤ n+1 := by
  rcases I.eq_empty_or_nonempty with h|h
  · simp [h]
  let j := I.min' h
  have he := (hi j (I.min'_mem h)).2
  have hp := zero_lt_one.trans hP
  have hu := (div_le_iff₀ (by positivity : 0 < S*P^j)).mp he
  have hs : I ⊆ Finset.Icc j (j+n) := by
    intro i hx
    refine Finset.mem_Icc.mpr ⟨I.min'_le _ hx,?_⟩
    have hl := (le_div_iff₀ (by positivity : 0 < S*P^i)).mp (hi i hx).1
    by_contra! hn'
    have hlt := zpow_lt_zpow_right₀ hP hn'
    rw [zpow_add₀ hp.ne',zpow_natCast] at hlt
    have hh : b*(S*P^j) < a*(S*P^i) :=
      (mul_le_mul_of_nonneg_right hn (by positivity)).trans_lt
        (by convert mul_lt_mul_of_pos_left hlt (mul_pos ha hS) using 1 <;> ring)
    exact hh.not_ge (hl.trans hu)
  refine (Finset.card_le_card hs).trans ?_
  rw [Int.card_Icc]
  omega

theorem selected_support_count (ha : 0 < a) (hn : b ≤ a*4^n)
    (hh : ChartMask a b c d H) (hM : 0 < M) (e : ℝ) (ψE : ℝ → ℝ)
    (i : ℤ) (x : (ℝ × ℝ) × (ℝ × ℝ)) (J : Finset Triple)
    (hJ : ∀ p ∈ J, p.1 = i ∧ selectedWeight e ψE H (dyadicParams M p) x.2.1 x.2.2 x.1 ≠ 0) :
    J.card ≤ 3*(n+1) := by
  have hG : (J.image (fun p => p.2.1)).card ≤ 3 := by
    refine dyadic_interval_count (X:=|gamma (shearB e) x.1.1 x.1.2|)
      (a:=1/2) (b:=2) (S:=1) (P:=2) (n:=2) (by norm_num) one_pos (by norm_num)
      (by norm_num) _ ?_
    intro k hk
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hk
    have hs : gamma (shearB e) x.1.1 x.1.2 / dyadic p.2.1 ∈ gBand := by
      by_contra h
      exact (hJ p hp).2 (by simp only [selectedWeight,dyadicParams,hh.band _ _ h,zero_mul])
    change |gamma _ _ _ / _| ∈ Icc _ _ at hs
    rw [abs_div,abs_of_pos (dyadic_pos _)] at hs
    rw [one_mul]
    exact hs
  have hR : (J.image (fun p => p.2.2)).card ≤ n+1 := by
    refine dyadic_interval_count (X:=x.2.2) (S:=M*dyadic i^2) (P:=4)
      ha (mul_pos hM (pow_pos (dyadic_pos _) _)) (by norm_num) hn _ ?_
    intro k hk
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hk
    let y := selectedCoordinate e (dyadicParams M p) x
    have hy : y.1 ∈ basicBox a b c d := by
      by_contra h
      have hz : H y = 0 := hh.outside h y.2
      exact (hJ p hp).2 (by change H y * _ = 0;rw [hz,zero_mul])
    have hw : x.2.2 / (M*dyadic p.1^2 * dyadic p.2.2^2) ∈ Icc a b := hy.1
    have he : dyadic p.2.2^2 = (4:ℝ)^p.2.2 := by
      rw [dyadic,← zpow_natCast,← zpow_mul, mul_comm,zpow_mul, zpow_natCast]
      norm_num
    rwa [(hJ p hp).1,he] at hw
  let K := J.image (fun p => p.2.1) ×ˢ J.image (fun p => p.2.2)
  have hi : InjOn Prod.snd (J : Set Triple) := by
    intro p h q h' he
    exact Prod.ext ((hJ p h).1.trans (hJ q h').1.symm) he
  have hsub : J.image Prod.snd ⊆ K := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp,Finset.mem_image_of_mem _ hp⟩
  have h := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hi,show K.card = _ from Finset.card_product _ _] at h
  exact h.trans (Nat.mul_le_mul hG hR)

end Flandrin.OpposingTemporal.Stationary.Low
