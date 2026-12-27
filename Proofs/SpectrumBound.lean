module
public import WeakAssembly
public import Mathlib.Algebra.Algebra.Spectrum.Basic

@[expose] public section

/-! An upper bound on the real quadratic form bounds the real part of the spectrum. -/
noncomputable section

namespace Wigner.Strip.Interior
open Wigner.Fock InnerProductSpace

/-- The shifted operator has dense range and is bounded below by the gap.
The proof uses the Hilbert-space argument of Mathlib's
`ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map`. -/
theorem spectrum_re_le_of_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {A : E →L[ℂ] E} {b : ℝ}
    (h : ∀ f : E, (inner ℂ f (A f)).re ≤ b * ‖f‖ ^ 2) :
    ∀ z ∈ spectrum ℂ A, z.re ≤ b := by
  intro z hz
  by_contra! hzb
  have hc : 0 < z.re - b := sub_pos.mpr hzb
  let T := algebraMap ℂ (E →L[ℂ] E) z - A
  have hT (f : E) : (z.re - b) * ‖f‖ ^ 2 ≤ ‖inner ℂ (T f) f‖ := by
    rw [norm_inner_symm]
    refine le_trans ?_ (Complex.re_le_norm _)
    change _ ≤ (inner ℂ f (z • f - A f)).re
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, sub_mul]
    exact sub_le_sub_left (h f) _
  apply spectrum.mem_iff.mp hz
  change IsUnit T
  rw [ContinuousLinearMap.isUnit_iff_bijective,
    ContinuousLinearMap.bijective_iff_dense_range_and_antilipschitz]
  constructor
  · rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro f hf
    by_contra hne
    have hpos : 0 < (z.re - b) * ‖f‖ ^ 2 :=
      mul_pos hc (pow_pos (norm_pos_iff.mpr hne) _)
    exact (not_le_of_gt hpos) (by simpa only [hf (T f) ⟨f, rfl⟩, norm_zero] using hT f)
  · refine ⟨(z.re - b)⁻¹.toNNReal, T.antilipschitz_of_bound (fun f => ?_)⟩
    rw [Real.coe_toNNReal _ (inv_pos.mpr hc).le, inv_mul_eq_div, le_div_iff₀ hc, mul_comm ‖f‖]
    by_cases hzero : f = 0
    · simp [hzero]
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hzero)
    rw [mul_assoc, ← sq]
    exact (hT f).trans (norm_inner_le_norm _ _)

/-- The real spectral upper bound in the physical wave space. -/
theorem spectrum_re_le {A : WaveSpace →L[ℂ] WaveSpace} {b : ℝ}
    (h : ∀ f : WaveSpace, (inner ℂ f (A f)).re ≤ b * ‖f‖ ^ 2) :
    ∀ z ∈ spectrum ℂ A, z.re ≤ b :=
  spectrum_re_le_of_inner h

#print axioms spectrum_re_le_of_inner
#print axioms spectrum_re_le
end Wigner.Strip.Interior
