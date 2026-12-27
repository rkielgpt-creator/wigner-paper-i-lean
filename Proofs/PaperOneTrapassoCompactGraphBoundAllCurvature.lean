module
public import PaperOneTrapassoAffineCompactGraphBound
public import PaperOneTrapassoCompactGraphBound

@[expose] public section

/-!
# Full compact graph pairing for continuous nonnegative curvature

There is no omitted affine case: either some point has positive
curvature, where the actual finite stopping proof applies, or every
curvature value is zero, where the exact single fixed Hilbert
pairing applies. The fixed universal constant dominates both cases,
without imposing an auxiliary curvature or support-scale premise.

-/
noncomputable section
namespace Wigner.PaperOneTrapasso
open Set MeasureTheory
open scoped ComplexConjugate

theorem graphCompact_all_curvature_constant_nonneg_dot :
    0≤max graphFiniteConstantDot (6/Real.pi) :=
  graphFiniteConstant_nonneg_dot.trans (le_max_left _ _)

/-- Exact actual compact support kernel, without a positive-curvature
existence premise. This is the uniform bound used for the subsequent
compact exhaustion and physical Wigner limit. -/
theorem physicalGraph_compact_curvature_bound_dot
    (F γ γ' κ : ℝ→ℝ)
    (hF : ∀ t,HasDerivAt F (γ t) t) (hγ : ∀ t,HasDerivAt γ (γ' t) t)
    (hγ' : ∀ t,HasDerivAt γ' (κ t) t)
    (hκ : Continuous κ) (hκ0 : ∀ t,0≤κ t)
    {ε : ℝ} (hε : 0<ε) {A B : ℝ} (hAB : A≤B)
    (u v : ℝ→ℂ) (huM : Measurable u) (hvM : Measurable v)
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (huS : ∀ y∉Icc A B,u y=0) (hvS : ∀ x∉Icc A B,v x=0) :
    Integrable (fun z : ℝ×ℝ=>conj (v z.1)*physicalGraphKernelDot
      (fun m=>2*Real.pi*γ m) ε z.1 z.2*u z.2) ((volume : Measure ℝ).prod volume) ∧
    ‖schurPairDot volume volume (fun z=>physicalGraphKernelDot (fun m=>2*Real.pi*γ m) ε z.1 z.2) u v‖≤
      max graphFiniteConstantDot (6/Real.pi)*
        (Real.sqrt (∫ x,‖v x‖^2)*Real.sqrt (∫ y,‖u y‖^2)) := by
  have hR : 0≤Real.sqrt (∫ x,‖v x‖^2)*Real.sqrt (∫ y,‖u y‖^2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  by_cases hp : ∃ t,0<κ t
  · obtain ⟨hI,hB⟩ := physicalGraph_compact_nonzero_curvature_bound_dot
      F γ γ' κ hF hγ hγ' hκ hκ0 hp hε hAB u v huM hvM hu hv huS hvS
    exact ⟨hI,hB.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hR)⟩
  · have hZero := curvature_zero_of_no_positive_dot κ hκ0 hp
    obtain ⟨hI,hB⟩ := physicalGraph_compact_zero_curvature_bound_dot
      F γ γ' κ hF hγ hγ' hκ hZero hε hAB u v huM hvM hu hv huS hvS
    exact ⟨hI,hB.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hR)⟩

#print axioms graphCompact_all_curvature_constant_nonneg_dot
#print axioms physicalGraph_compact_curvature_bound_dot
end Wigner.PaperOneTrapasso
