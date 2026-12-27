module
public import EndpointViolation
public import OvalLocalizationDilation
public import OvalExcessConverse

@[expose] public section

/-! The shifted two-mode compression in Paper I, Theorem 5.6.
This extends the inner-product argument of OvalVacuumCompression to any
positive Planck scale, then uses the physical entries of EndpointCompression. -/
noncomputable section
namespace Wigner.Strip.Endpoint
open Real MeasureTheory Set Filter Topology Wigner.Fock Wigner.Strip.Interior Wigner.Oval
open scoped ComplexConjugate Pointwise

/-- Cauchy-Schwarz for the shifted physical complement on orthogonal unit waves. -/
theorem scale_orthogonal_compression {h : ℝ} (hh : 0 < h) {K : Set ℂ} {E : ℝ}
    (hk : IsCompact K)
    (hE : localizationExcess hh hk ≤ E)
    {f g : WaveSpace} (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (hfg : inner ℂ g f = 0) :
    ‖∫ z in K, wignerLp h f g z‖^2 ≤
      (1 + E - (∫ z in K, wignerLp h f f z).re) *
      (1 + E - (∫ z in K, wignerLp h g g z).re) := by
  let A := localization hh hk
  let Q := fun x y : WaveSpace => (↑(1+E) : ℂ) * inner ℂ x y - inner ℂ x (A y)
  have hs (x y : WaveSpace) : conj (Q y x) = Q x y := by
    unfold Q
    rw [map_sub, map_mul, Complex.conj_ofReal, inner_conj_symm, inner_conj_symm]
    exact congrArg (_ - ·) ((localization_selfAdjoint hh hk).isSymmetric x y)
  have hd (x : WaveSpace) : (Q x x).re =
      (1+E) * ‖x‖^2 - (∫ z in K, wignerLp h x x z).re := by
    unfold Q A
    rw [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,localization_inner]
    rw [show (inner ℂ x x).re = ‖x‖^2 from (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm]
  let q : PreInnerProductSpace.Core ℂ WaveSpace := {
    inner := Q
    conj_inner_symm := hs
    re_inner_nonneg := by
      intro x
      change 0 ≤ (Q x x).re
      rw [hd]
      exact sub_nonneg.mpr (((localizationExcess_le_iff hh hk).mp hE).2 x)
    add_left := by
      intro x y z
      simp only [Q,inner_add_left]
      ring
    smul_left := by
      intro x y c
      simp only [Q,inner_smul_left]
      ring }
  have hb : ‖Q f g‖ * ‖Q g f‖ ≤ (Q f f).re * (Q g g).re :=
    @InnerProductSpace.Core.inner_mul_inner_self_le ℂ WaveSpace _ _ _ q f g
  rw [← hs f g,RCLike.norm_conj,← sq,hd,hd,hf,hg,one_pow,mul_one] at hb
  have he : Q g f = -(∫ z in K, wignerLp h f g z) := by
    unfold Q A
    rw [hfg,mul_zero,zero_sub,localization_inner]
  rwa [he,norm_neg] at hb


theorem critical_compression {k : ℕ} (hk : 1 ≤ k) (hc : IsCompact (shape k))
    (hh : 0 < (k:ℝ)⁻¹) {E : ℝ} (hE : localizationExcess hh hc ≤ E) :
    gapEntry k 0 k ^ 2 ≤ (gapEntry k 0 0 + E) * (gapEntry k k k + E) := by
  have ho := hermiteLp_orthonormal hh
  have hb := scale_orthogonal_compression hh hc hE
    (ho.norm_eq_one 0) (ho.norm_eq_one k) (ho.inner_eq_zero (by omega))
  have he (m n : ℕ) :
      (∫ z in shape k, wignerLp (k:ℝ)⁻¹ (hermiteLp hh n) (hermiteLp hh m) z) =
        (if m = n then (1:ℂ) else 0) - (gapEntry k n m : ℂ) := by
    have h := gapEntry_physical hc hh n m
    change inner ℂ (hermiteLp hh m)
      (hermiteLp hh n - localization hh hc (hermiteLp hh n)) = _ at h
    rw [inner_sub_right, orthonormal_iff_ite.mp ho, localization_inner] at h
    rw [← h, sub_sub_cancel]
  simp only [he, show k ≠ 0 by omega, ite_false, ite_true, zero_sub, norm_neg,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.sub_re, Complex.one_re,
    Complex.ofReal_re] at hb
  convert hb using 1
  ring

#print axioms scale_orthogonal_compression
#print axioms critical_compression
end Wigner.Strip.Endpoint
