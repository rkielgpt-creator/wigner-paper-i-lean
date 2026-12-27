module
public import OpposingLowResidualStrip

@[expose] public section

/-! A joint majorant which gains one power of the input energy and
one power of the width of an arbitrary translated time strip. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.InverseCutoff
open Flandrin.OpposingCutoff.Small (LowMask lowWeight lowWeight_bound)
open Flandrin.OpposingShell (Data dyadic dyadic_pos)
open scoped Classical Real Interval ComplexConjugate
variable {a b c d e M T d₀ B C : ℝ} {H : VAmplitude}
variable {j : ℕ} {χ : ℝ → ℝ} {m : ℝ × ℝ → ℂ} {i : ℤ}

abbrev ResidualPoint := (ℝ × ℝ) × (ℝ × ℝ)

def residualDensity (e M s T : ℝ) (j : ℕ) (χ : ℝ → ℝ) (m : ℝ × ℝ → ℂ) (ℓ : ℕ)
    (ψE : ℝ → ℝ) (H : VAmplitude) (J : Finset Triple) (i : ℤ) (v f : Data ℝ)
    (x : ResidualPoint) :=
  lowDensity e M j χ m ℓ x.1 x.2.1 x.2.2 *
    (residualWeight e M s T ψE H J i x * (conj (v x.2.1)*f x.2.2))

def stripPart (e q A W : ℝ) (G : ResidualPoint → ℂ) (x : ResidualPoint) :=
  if x.1 ∈ timeStrip e q W ∧ x.2.2 ≤ A then G x else 0

def stripMajor (e q A W : ℝ) (v f : Data ℝ) (D L : ℝ) (x : ResidualPoint) :=
  (timeStrip e q W).indicator (fun _ => D) x.1 * (tinyMajor L v x.2.1 * tinyMajor A f x.2.2)

theorem residualDensity_major {s : ℝ} {ψE : ℝ → ℝ} {J : Finset Triple}
    (hM : 0 < M) (hT : 0 < T) (hh : ChartMask a b c d H)
    (hm : LowMask (paperB e) (dyadic i) d₀ m) (hB : 0 ≤ B)
    (hb : ∀ p, ‖lowWeight e M j χ m p‖ ≤ B) (hC : 0 ≤ C)
    (hc : ∀ x, ‖residualWeight e M s T ψE H J i x‖ ≤ C)
    (A W : ℝ) (ℓ : ℕ) (v f : Data ℝ) {x : ResidualPoint}
    (hx : x.1 ∈ Function.support m) (hU : 0 < x.2.1) (hV : 0 < x.2.2) :
    ‖stripPart e (dyadic i) A W (residualDensity e M s T j χ m ℓ ψE H J i v f) x‖ ≤
      stripMajor e (dyadic i) A W v f (B*(dyadic i^2)⁻¹*Real.pi^2*C)
        (max ((2*T)^2) d*M) x := by
  have hf := tinyMajor_nonneg A f x.2.2
  have hv := tinyMajor_nonneg (max ((2*T)^2) d*M) v x.2.1
  have hq := dyadic_pos i
  unfold stripPart stripMajor
  by_cases ht : x.1 ∈ timeStrip e (dyadic i) W
  swap
  · simp [ht]
  rw [indicator_of_mem ht]
  by_cases ha : x.2.2 ≤ A
  swap
  · simp only [ha,and_false,ite_false,norm_zero]
    positivity
  rw [ite_eq_left ⟨ht,ha⟩]
  by_cases hz : residualWeight e M s T ψE H J i x = 0
  · simp only [residualDensity,hz,mul_zero,zero_mul,norm_zero]
    positivity
  have hu := residualWeight_support hh hT hM hz
  have h₁ := tinyMajor_le v ⟨hU.le,hu⟩
  have h₂ := tinyMajor_le f ⟨hV.le,ha⟩
  have h₃ := tinyPrefactor (shearB_one_le e) M hq (hm.band x.1 hx).1
  have h₄ := retained_radial_contraction (zero_lt_one.trans_le (shearB_one_le e))
    (one_div_pos.mpr hM).le x.1.1 x.1.2 hU.le hV.le ℓ
  have h₅ := mul_le_mul (mul_le_mul (hb x.1) h₃ (norm_nonneg _) hB) h₄ (norm_nonneg _)
    (by positivity)
  simp only [residualDensity,lowDensity,norm_mul,RCLike.norm_conj]
  calc
    _ ≤ B*(dyadic i^2)⁻¹ * (Real.pi^2*√x.2.1*√x.2.2) *
        (C*(‖v x.2.1‖*‖f x.2.2‖)) := by
      exact mul_le_mul h₅ (mul_le_mul_of_nonneg_right (hc x) (by positivity))
        (by positivity) (by positivity)
    _ = B*(dyadic i^2)⁻¹*Real.pi^2*C * ((√x.2.1*‖v x.2.1‖)*(√x.2.2*‖f x.2.2‖)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (by positivity) hv) (by positivity)

end Flandrin.OpposingTemporal.Stationary.Low
