module
public import CompareShears
public import SupplementGraphShearWeyl
public import ShearVacuumCoherent

@[expose] public section
noncomputable section
namespace Flandrin.InverseCutoff
open MeasureTheory Matrix Wigner.SupplementPV Graph FixedCount Complex
open scoped Matrix Real ComplexInnerProductSpace
variable {d : ℕ}

/-- The phase matrix in angular coordinates is the Gram matrix of
the shear used to disprove commutation, with the frequency conversion. -/
theorem gram_link (d : ℕ) (ε : ℝ) : shearAxis d ε = (2 * π) • shearGram d ε :=
  shearAxis_gram d ε

theorem gram_pairing (ε : ℝ) (p : ℝ × ℝ)
    (h : good (shearAxis d ε) (shearAxis d (-ε)) p.2 p.1)
    {F G : PhysicalH d} (hF : IsSchwartzWave F) (hG : IsSchwartzWave G) :
    undampedForm ε p F G = (factor (mix (shearAxis d ε) (shearAxis d (-ε)) p.1 p.2):ℂ)⁻¹ *
      ⟪G,physicalFamily (shearAxis d ε) (shearAxis d (-ε)) p F⟫ := by
  have he : undampedForm ε p F G =
      ⟪G,totalOp (mix (shearAxis d ε) (shearAxis d (-ε)) p.1 p.2) F⟫ :=
    undamped_mix false ε p.1 p.2 h hF hG
  rw [he]
  exact inner_smul_right _ _ _

#print axioms gram_link
#print axioms gram_pairing
end Flandrin.InverseCutoff
