module
public import WignerSupplementPhysicalOriginal
public import WignerSupplementLiteralGraphMaskWeylDot

@[expose] public section
noncomputable section
namespace Flandrin.Graph
open MeasureTheory Wigner.SupplementPV Flandrin.FixedCount
open scoped ContDiff ComplexInnerProductSpace

/-- The smooth scalar multiplier in the original two coordinates and its
literal Weyl coefficient identity on a fixed square around the origin. -/
theorem physical_weyl_coefficient_square {d : ℕ} {P Q : Mat d}
    (hp : P.IsSymm) (hq : Q.IsSymm) :
    ∃ R : ℝ, 0 < R ∧ ∃ m : ℝ × ℝ → ℂ, ContDiff ℝ ∞ m ∧
      ∀ p : ℝ × ℝ, |p.1| ≤ 2*R → |p.2| ≤ 2*R →
      let D := (1 + paperJ d * mix P Q p.1 p.2).det
      0 < D ∧ m p = (Real.sqrt D : ℂ)⁻¹ ∧
      ∀ u v : PhysicalH d, IsSchwartzWave u → IsSchwartzWave v →
        localGraphWeylCoefficientDot P Q p u v = m p * ⟪v, localPhysical P Q p u⟫ := by
  obtain ⟨R,hR,μ,hμ⟩ := localGraphSchwartzAmplitude_exists_dot P Q
  refine ⟨R,hR,fun p => μ (WithLp.toLp 2 p),?_,?_⟩
  · exact (μ.smooth ⊤).comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.contDiff
  intro p hx hy
  obtain ⟨hD,hm⟩ := hμ p (by linarith) (by linarith)
  refine ⟨hD,hm,?_⟩
  intro u v hu hv
  simp only [hm]
  exact localGraphWeylCoefficient_eq_dot P Q hp hq p hD u v hu hv

#check physical_weyl_coefficient_square
#print axioms physical_weyl_coefficient_square

/-- The physical estimate applied to the Weyl symbol exp(-i q_{xP+yQ}).
The same bounded operator represents the original Lebesgue pairing
for every Schwartz pair at the chosen mask, scale and modulation. -/
theorem supplement52_physical_weyl {d : ℕ} {P Q : Mat d}
    (hd : 0 < d) (hp : P.PosDef) (hq : Q.PosDef) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ J : ℕ → ℝ, ∀ A : ℝ × ℝ → ℂ, ContDiff ℝ ∞ A →
        ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
        ∀ (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ),
        (∀ p ∈ s, PaperDyadicBumpDot J (ψ p)) →
        (∀ p ∈ s, PaperDyadicBumpDot J (χ p)) →
        ∀ a b : ℝ, ∃ F : PhysicalH d →L[ℂ] PhysicalH d,
          ‖F‖ ≤ M ∧ ∀ u v : PhysicalH d, IsSchwartzWave u → IsSchwartzWave v →
            Integrable (fun p : ℝ × ℝ => paperOriginalArrayKernelDot s r a b ψ χ p *
              (A p * localGraphWeylCoefficientDot P Q p u v)) volume ∧
            ⟪v, F u⟫ = ∫ p : ℝ × ℝ, paperOriginalArrayKernelDot s r a b ψ χ p *
              (A p * localGraphWeylCoefficientDot P Q p u v) := by
  obtain ⟨R,hR,m,hm,heq⟩ := physical_weyl_coefficient_square
    hp.isHermitian.isSymm hq.isHermitian.isSymm
  obtain ⟨ρ,hρ,h⟩ := supplement52_physical_original hd hp hq
  refine ⟨min R ρ,lt_min hR hρ,?_⟩
  intro J A hA
  obtain ⟨M,hM,hbound⟩ := h J (fun p => A p * m p) (hA.mul hm)
  refine ⟨M,hM,?_⟩
  intro r hr hrr s ψ χ hψ hχ a b
  obtain ⟨F,hF,hFM⟩ := hbound r hr (le_min_iff.mp hrr).2 s ψ χ hψ hχ a b
  refine ⟨F,hFM,?_⟩
  intro u v hu hv
  obtain ⟨hi,hFu⟩ := hF u
  have he : (fun p : ℝ × ℝ => paperOriginalArrayKernelDot s r a b ψ χ p *
      (A p * localGraphWeylCoefficientDot P Q p u v)) =
      fun p => ⟪v, paperOriginalArrayKernelDot s r a b ψ χ p •
        ((A p * m p) • localPhysical P Q p u)⟫ := by
    funext p
    by_cases hz : paperOriginalArrayKernelDot s r a b ψ χ p = 0
    · simp [hz]
    obtain ⟨hx,hy⟩ := paperOriginalArrayKernel_support_dot s r a b (paperDyadicBudgetDot J)
      hr ψ χ (fun i hi => (hψ i hi).localBump) (fun i hi => (hχ i hi).localBump) hz
    have hsmall := mul_le_mul_of_nonneg_left (le_min_iff.mp hrr).1 (by norm_num : (0:ℝ) ≤ 2)
    rw [(heq p (hx.trans hsmall) (hy.trans hsmall)).2.2 u v hu hv,
      inner_smul_right, inner_smul_right, mul_assoc (A p)]
  rw [he,hFu]
  exact ⟨(innerSL ℂ v).integrable_comp hi,(integral_inner hi v).symm⟩

#check supplement52_physical_weyl
#print axioms supplement52_physical_weyl
end Flandrin.Graph
