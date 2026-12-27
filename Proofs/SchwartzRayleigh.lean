module
public import Forms
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

@[expose] public section

/-!
# Normalized physical Schwartz witnesses for a strict Rayleigh inequality

OUR-ADAPTATION. This applies the density of Schwartz functions in physical
Lebesgue L² to the strict inequalities in the frozen Wigner manuscript
(37937ab3fd8f2eaefcfdee99b09dd80ef641270f). It keeps the same bounded
operator and preserves the prescribed lower bound after normalization.
-/

namespace Flandrin

open MeasureTheory Complex Set
open scoped ComplexInnerProductSpace ComplexConjugate
noncomputable section

/-- Approximate inside the open cone where the homogeneous strict inequality
holds, then rescale the Schwartz function itself to physical L² norm one. -/
theorem schwartz_rayleigh_gt {d : ℕ} (L : PhysicalH d →L[ℂ] PhysicalH d) (M : ℝ)
    {G : PhysicalH d} (hG : ‖G‖ = 1) (h : M < (⟪G, L G⟫ : ℂ).re) :
    ∃ f : SchwartzMap (Fin d → ℝ) ℂ, ‖f.toLp 2 volume‖ = 1 ∧
      M < (⟪f.toLp 2 volume, L (f.toLp 2 volume)⟫ : ℂ).re := by
  let U : Set (PhysicalH d) := {v | M * ‖v‖ ^ 2 < (⟪v, L v⟫ : ℂ).re}
  have ho : IsOpen U :=
    isOpen_lt (by fun_prop) (Complex.continuous_re.comp (continuous_id.inner L.continuous))
  have hg : G ∈ U := by simpa [U, hG] using h
  have hd : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure (Fin d → ℝ))) :=
    SchwartzMap.denseRange_toLpCLM (by norm_num)
  obtain ⟨f, hf⟩ := hd.exists_mem_open ho ⟨G, hg⟩
  let F : PhysicalH d := f.toLp 2 volume
  change M * ‖F‖ ^ 2 < (⟪F, L F⟫ : ℂ).re at hf
  have hF : ‖F‖ ≠ 0 := by
    intro hz
    simp [norm_eq_zero.mp hz] at hf
  let c : ℝ := ‖F‖⁻¹
  have hc : 0 < c := inv_pos.mpr (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hF))
  have hs : ((c : ℂ) • f).toLp 2 volume = (c : ℂ) • F :=
    map_smul (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (Fin d → ℝ))) (c : ℂ) f
  refine ⟨(c : ℂ) • f, ?_⟩
  rw [hs]
  constructor
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
    exact inv_mul_cancel₀ hF
  · rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
      ← Complex.ofReal_mul, Complex.re_ofReal_mul, ← sq]
    dsimp only [c]
    rw [inv_pow, inv_mul_eq_div]
    exact (lt_div_iff₀ (sq_pos_of_ne_zero hF)).mpr hf

/-- The L² normalization is the actual Lebesgue integral of the test function. -/
theorem schwartz_integral_norm_sq {d : ℕ} (f : SchwartzMap (Fin d → ℝ) ℂ)
    (hf : ‖f.toLp 2 volume‖ = 1) : (∫ x, ‖f x‖ ^ 2) = 1 := by
  let F : PhysicalH d := f.toLp 2 volume
  have he : (F : (Fin d → ℝ) → ℂ) =ᵐ[volume] f := f.coeFn_toLp (by norm_num) volume
  have hh : (⟪F, F⟫ : ℂ) = ((∫ x, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    rw [MeasureTheory.L2.inner_def, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  change ‖F‖ = 1 at hf
  rw [inner_self_eq_norm_sq_to_K, hf] at hh
  simpa using (congrArg Complex.re hh).symm

/-- The literal lag integral on the given Schwartz functions agrees pointwise
with the physical Wigner form on their L² equivalence classes. -/
theorem schwartz_wigner_eq {d : ℕ} (f g : SchwartzMap (Fin d → ℝ) ℂ) (x : PhaseX d) :
    wignerN f g (qCoord x) (pCoord x) =
      wignerPhase (f.toLp 2 volume) (g.toLp 2 volume) x := by
  rw [literalHilbert]
  exact wigner_hilbert f g _ _ (f.coeFn_toLp (by norm_num) volume)
    (g.coeFn_toLp (by norm_num) volume) _ _

#print axioms schwartz_rayleigh_gt
#print axioms schwartz_integral_norm_sq
#print axioms schwartz_wigner_eq

end
end Flandrin
