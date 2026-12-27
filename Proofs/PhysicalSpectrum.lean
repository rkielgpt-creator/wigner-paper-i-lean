module
public import LocalizationSymmetry
public import SpectrumBound
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Normed.Operator.Mul

@[expose] public section

/-! Spectrum of the physical localization. Nonemptiness uses the resolvent
argument of Mathlib.Analysis.Normed.Algebra.GelfandFormula (Jireh Loreaux,
Apache 2.0), specialized here to avoid the full Gelfand theory. -/
noncomputable section
namespace Wigner.Strip.Interior
open Set MeasureTheory Real Filter Topology Wigner.Fock
open scoped ComplexConjugate

private theorem complex_nonempty {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] [Nontrivial A] (a : A) : (spectrum ℂ a).Nonempty := by
  by_contra h
  have hu (z : ℂ) : z ∈ resolventSet ℂ a := by
    by_contra hn
    exact h ⟨z,hn⟩
  have hd : Differentiable ℂ (resolvent a : ℂ → A) := by
    intro z
    have hi : HasFDerivAt Ring.inverse _ (algebraMap ℂ A z - a) :=
      hasFDerivAt_ringInverse (𝕜 := ℂ) (hu z).unit
    have hg : HasDerivAt (fun k => algebraMap ℂ A k - a) 1 z := by
      simpa using! (Algebra.linearMap ℂ A).hasDerivAt.sub_const a
    exact (hi.comp_hasDerivAt z hg).differentiableAt
  have he := hd.apply_eq_of_tendsto_cocompact 0 (c := 0) (by
    simpa [Metric.cobounded_eq_cocompact] using resolvent_tendsto_cobounded a (𝕜 := ℂ))
  have hv := spectrum.isUnit_resolvent.mp (hu 0)
  rw [he] at hv
  exact not_isUnit_zero hv

private theorem spectrum_real {A : WaveSpace →L[ℂ] WaveSpace} (ha : IsSelfAdjoint A)
    {z : ℂ} (hz : z ∈ spectrum ℂ A) : z.im = 0 := by
  have hr (f : WaveSpace) : (inner ℂ f (A f)).im = 0 := by
    have he : ContinuousLinearMap.adjoint A = A := ha
    have h := ContinuousLinearMap.adjoint_inner_right A f f
    rw [he, ← inner_conj_symm] at h
    have him := congrArg Complex.im h
    rw [Complex.conj_im] at him
    rw [← inner_conj_symm, Complex.conj_im]
    linarith
  have h (c : ℂ) (hn : c ≠ 0) (hc : c.re = 0) : (c * z).re ≤ 0 := by
    have hs : c * z ∈ spectrum ℂ (c • A) :=
      (spectrum.smul_mem_smul_iff (r := Units.mk0 c hn)).mpr hz
    refine spectrum_re_le (b := 0) ?_ _ hs
    intro f
    change (inner ℂ f (c • A f)).re ≤ _
    rw [inner_smul_right, Complex.mul_re, hc, hr, zero_mul, mul_zero, sub_zero, zero_mul]
  have hl := h Complex.I Complex.I_ne_zero rfl
  have hu := h (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero) (by simp)
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.neg_re,
    zero_mul, one_mul, neg_mul] at hl hu
  linarith

theorem localization_spectrum {K : Set ℂ} (hk : IsCompact K) {h : ℝ} (hh : 0 < h)
    {b : ℝ} (hf : ∀ f : WaveSpace, (∫ z in K, wignerLp h f f z).re ≤ b * ‖f‖^2) :
    spectrum ℂ (localization hh hk) =
      (algebraMap ℝ ℂ) '' spectrum ℝ (localization hh hk) ∧
    (spectrum ℝ (localization hh hk)).Nonempty ∧
    sSup (spectrum ℝ (localization hh hk)) ≤ b := by
  have : Nontrivial WaveSpace := ⟨0, hermiteLp hh 0,
    Ne.symm ((hermiteLp_orthonormal hh).ne_zero 0)⟩
  let T := localization hh hk
  have hm : (algebraMap ℝ ℂ) '' spectrum ℝ T = spectrum ℂ T :=
    by
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact (spectrum.algebraMap_mem_iff ℂ).mpr hx
      intro hz
      have him := spectrum_real (localization_selfAdjoint hk hh) hz
      have he : algebraMap ℝ ℂ z.re = z := Complex.ext rfl (by simpa using him.symm)
      exact ⟨z.re,(spectrum.algebraMap_mem_iff ℂ).mp (by rwa [he]),he⟩
  have hne := complex_nonempty T
  rw [← hm, image_nonempty] at hne
  have hb : ∀ z ∈ spectrum ℂ T, z.re ≤ b := spectrum_re_le (by
    intro f
    rw [show T = localization hh hk from rfl, localization_inner]
    exact hf f)
  refine ⟨hm.symm, hne, csSup_le hne ?_⟩
  intro t ht
  exact hb (algebraMap ℝ ℂ t) ((spectrum.algebraMap_mem_iff ℂ).mpr ht)

#print axioms localization_spectrum
#print axioms complex_nonempty
#print axioms spectrum_real
end Wigner.Strip.Interior
