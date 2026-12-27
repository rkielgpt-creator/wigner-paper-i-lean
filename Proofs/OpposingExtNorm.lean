module
public import OpposingExtIdentity
public import OpposingExtMajor

@[expose] public section
noncomputable section
namespace Flandrin.OpposingShell
open MeasureTheory Real Set InverseCutoff OpposingGlobal OpposingGlobal.Swap OpposingCutoff.Small
open Wigner.Opposing.Tube OpposingTemporal.Stationary.Low
open scoped ComplexConjugate ComplexInnerProductSpace

theorem exterior_norm {e M s a R T D : ℝ} {χ : ℝ → ℝ} {m : ℤ → ℝ × ℝ → ℂ} {i : ℤ}
    (he : 0 < e) (hM : 0 < M) (hq' : dyadic i ≤ 1)
    (hm : LowMask (paperB e) (dyadic i) 1 (m i)) (hχ : Continuous χ) (j : ℕ)
    {W : ℝ × ℝ → ℝ} (hw : Integrable W volume)
    (hW : ∀ᵐ p ∂volume, ∀ X Y,
      ‖exteriorKernel e M (dyadic i) j χ (m i) X Y p‖ ≤ W p * wideDecay X * wideDecay Y)
    (hD : 0 ≤ D) (hc : ∀ X Y, exteriorMask s a R T Y X ≠ 0 →
      ‖∫ p, exteriorKernel e M (dyadic i) j χ (m i) X Y p‖ ≤
        D/(M*dyadic i)^3 * wideDecay X * wideDecay Y) :
    ‖exteriorBlocks e hM j χ m s a R T i‖ ≤ 3*D*wideDecayNorm^2 / (M*dyadic i) := by
  have hq := dyadic_pos i
  apply wide_pair_bound (by positivity)
  intro f g
  rw [exterior_pairing he hM hq' hm hχ j hw hW,norm_mul,norm_pow,
    Complex.norm_of_nonneg (mul_pos hM hq).le]
  have hs := exterior_difference_bound (by positivity)
    (exteriorKernel e M (dyadic i) j χ (m i)) hc
    (inputScale hM hq f) (scaler 4 hM g)
  refine (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans_eq ?_
  rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]
  field_simp

#print axioms exterior_norm
end Flandrin.OpposingShell
