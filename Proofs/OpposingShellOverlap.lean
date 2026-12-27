module
public import OpposingShellMultiplier

@[expose] public section

noncomputable section
namespace Flandrin.OpposingShell
open Real Finset
open scoped ComplexConjugate InnerProductSpace
variable {ι κ τ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory ContinuousLinearMap
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem space_sq (f : Space μ) : ‖f‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
  have he : ⟪f,f⟫_ℂ = ((∫ x, ‖f x‖^2 ∂μ : ℝ):ℂ) := by
    rw [L2.inner_def,← integral_complex_ofReal]
    apply integral_congr_ae
    exact ae_of_all _ fun _ => by dsimp only; rw [inner_self_eq_norm_sq_to_K];simp
  rw [inner_self_eq_norm_sq_to_K] at he
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  exact he

theorem space_integrable (f : Space μ) : Integrable (fun x => ‖f x‖^2) μ :=
  (memLp_two_iff_integrable_sq_norm (Lp.memLp f).aestronglyMeasurable).mp (Lp.memLp f)

theorem Symbol.action_energy (m : Symbol X) (f : Space μ) :
    ‖m.action f‖^2 = ∫ x, ‖m.value x‖^2 * ‖f x‖^2 ∂μ ∧
    Integrable (fun x => ‖m.value x‖^2 * ‖f x‖^2) μ := by
  have he : (fun x => ‖m.action f x‖^2) =ᵐ[μ] fun x => ‖m.value x‖^2 * ‖f x‖^2 := by
    filter_upwards [m.ae_action f] with x hx
    rw [hx,norm_mul,mul_pow]
  exact ⟨(space_sq _).trans (integral_congr_ae he),(space_integrable _).congr he⟩

structure Overlap (m : ι → Symbol X) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  pointwise : ∀ (s : Finset ι) (x : X), ∑ i ∈ s, ‖(m i).value x‖^2 ≤ C^2

variable {m : ι → Symbol X} {C : ℝ}

theorem Overlap.star (h : Overlap m C) : Overlap (fun i => (m i).starSymbol) C := by
  refine ⟨h.nonneg,?_⟩
  intro s x
  simpa only [Symbol.starSymbol,Complex.norm_conj] using h.pointwise s x

theorem Overlap.analysis (h : Overlap m C) (U : Unitary μ) :
    Bessel (fun i => (m i).cutoff U) C := by
  refine ⟨h.nonneg,?_⟩
  intro s f
  have hi (i : ι) (_ : i ∈ s) := ((m i).action_energy (U f)).2
  have hi' := integrable_finsetSum s hi
  calc
    _ = ∫ x, ∑ i ∈ s, ‖(m i).value x‖^2 * ‖U f x‖^2 ∂μ := by
      rw [integral_finsetSum s hi]
      apply sum_congr rfl
      intro i _
      rw [← U.norm_map ((m i).cutoff U f),Symbol.apply_cutoff]
      exact ((m i).action_energy (U f)).1
    _ ≤ ∫ x, C^2 * ‖U f x‖^2 ∂μ := by
      apply integral_mono hi' ((space_integrable (U f)).const_mul _)
      intro x
      dsimp only
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (h.pointwise s x) (sq_nonneg _)
    _ = (C*‖f‖)^2 := by rw [integral_const_mul,← space_sq,U.norm_map,mul_pow]

theorem Overlap.adjoint (h : Overlap m C) (U : Unitary μ) :
    Bessel (fun i => ContinuousLinearMap.adjoint ((m i).cutoff U)) C := by
  simp only [Symbol.adjoint_cutoff]
  exact h.star.analysis U

end Flandrin.OpposingShell
