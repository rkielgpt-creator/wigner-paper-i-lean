module
public import OpposingLowSquareWindows
public import OpposingLowSelectionProfile

@[expose] public section

/-! Input localization for profiles whose product with the partition
has compact chart support. The radial interval has the exact energy
scale, including when the normalized time exceeds a detuning. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff

theorem actual_profile_input {a b c d : ℝ} {H : VAmplitude}
    (hh : ChartMask a b c d (actualChart H)) (e a₁ c₁ L c₀ : ℝ) (j : ℕ)
    (χ ψ ψE : ℝ → ℝ) {p : Params} (hq : 0 < p.q) (hp : 0 < inputScale p)
    (n : ℕ) (u v : ℝ) (hv : v ∉ Icc (inputScale p*a) (inputScale p*b)) :
    actualBand e a₁ c₁ L c₀ j χ ψ ψE H p n u v = 0 := by
  have hw : v / inputScale p ∉ Icc a b := by
    intro h
    exact hv ⟨by rw [mul_comm]; exact (le_div_iff₀ hp).mp h.1,
      by rw [mul_comm]; exact (div_le_iff₀ hp).mp h.2⟩
  have hz (z g : ℝ) : actualAmplitude e a₁ c₁ L c₀ ψ ψE H p
      ((v/inputScale p,z,u/p.R),g) = 0 := by
    have hh' : actualChart H ((v/inputScale p,z,u/p.R),g) = 0 :=
      hh.outside (fun hx => hw hx.1) g
    change H ((v/inputScale p,z,u/p.R),g) * (actualZ z:ℂ) = 0 at hh'
    rcases mul_eq_zero.mp hh' with h | h
    · simp only [actualAmplitude,h,zero_mul]
    · simp only [actualAmplitude,actualShell,mul_div_cancel_left₀ _ hq.ne']
      split <;> simp [h]
  simp only [actualBand,radialBand,hz,zero_mul,mul_zero,intervalIntegral.integral_zero]

theorem actual_profile_restrict {a b c d M : ℝ} {H : VAmplitude} (hh : ChartMask a b c d (actualChart H))
    (e a₁ c₁ L c₀ : ℝ) (j : ℕ) (χ ψ ψE : ℝ → ℝ) (hM : 0 < M) {J : Finset Triple}
    (hJ : ∀ p ∈ J, tinyEnergy M (dyadic p.1) ≤ inputScale (dyadicParams M p)*a)
    (i : ℤ) (n : ℕ) (v f g : Data ℝ) (hg : ∀ᵐ V, tinyEnergy M (dyadic i) ≤ V → g V = f V) :
    scalarFiberPair (actualBand e a₁ c₁ L c₀ j χ ψ ψE H) M J i n v g =
      scalarFiberPair (actualBand e a₁ c₁ L c₀ j χ ψ ψE H) M J i n v f := by
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hp
  have ha := hJ p h₁
  rw [h₂] at ha
  have hs : 0 < inputScale (dyadicParams M p) :=
    mul_pos (mul_pos hM (pow_pos (dyadic_pos _) _)) (pow_pos (dyadic_pos _) _)
  apply integral_congr_ae
  filter_upwards with u
  apply congrArg (conj (v u) * ·)
  apply integral_congr_ae
  filter_upwards [hg] with V hv
  rcases lt_or_ge V (tinyEnergy M (dyadic i)) with h|h
  · rw [actual_profile_input hh e a₁ c₁ L c₀ j χ ψ ψE (p:=dyadicParams M p) (dyadic_pos _) hs n u V (fun hv => (h.trans_le ha).not_ge hv.1),zero_mul,zero_mul]
  · rw [hv h]

end Flandrin.OpposingTemporal.Stationary.Low
