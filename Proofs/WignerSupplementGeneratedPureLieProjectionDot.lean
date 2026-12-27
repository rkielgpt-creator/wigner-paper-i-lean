module
public import WignerSupplementActualMaxFrameDerivativesDot
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

/-! The genuine generated Lie subalgebra of the pure bidegree
Taylor bracket words. It may be a proper subalgebra, including
zero. The actual ambient coefficients are projected by a fixed
linear retraction of this subspace, which preserves every actual
word and every degree downspan. Thus no ambient full-rank premise
is used for the maximum-frame derivative receiver. -/
noncomputable section
namespace Wigner.SupplementPV.AnalyticWordControlDot
open WignerPaperISteinStreet Set

variable {E : Type*} [LieRing E] [LieAlgebra ℝ E]

attribute [local instance 100] LieRing.ofAssociativeRing
def paperLiePureBracketDot : E →ₗ[ℝ] E →ₗ[ℝ] E :=
  (LieAlgebra.ad ℝ E).toLinearMap

@[simp] theorem paperLiePureBracket_apply_dot (x y : E) :
    paperLiePureBracketDot x y = ⁅x,y⁆ := rfl

def paperLiePureWordAmbientDot (X Y : ℕ → E) : PureBigradedBracketWordDot → E :=
  pureWordEvalDot paperLiePureBracketDot X Y

@[simp] theorem paperLiePureWordAmbient_bracket_dot (X Y : ℕ → E)
    (a b : PureBigradedBracketWordDot) :
    paperLiePureWordAmbientDot X Y (.bracket a b) =
      ⁅paperLiePureWordAmbientDot X Y a,paperLiePureWordAmbientDot X Y b⁆ := rfl

/-- The exact linear span of all original pure bracket words is
already a Lie subalgebra. -/
def paperGeneratedPureLieDot (X Y : ℕ → E) : LieSubalgebra ℝ E where
  toSubmodule := Submodule.span ℝ (Set.range (paperLiePureWordAmbientDot X Y))
  lie_mem' := by
    intro x y hx hy
    let T := Submodule.span ℝ (Set.range (paperLiePureWordAmbientDot X Y))
    change x ∈ T at hx
    change y ∈ T at hy
    change ⁅x,y⁆ ∈ T
    refine Submodule.span_induction₂ (p := fun x y _ _ => ⁅x,y⁆ ∈ T)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
    · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
      exact Submodule.subset_span ⟨.bracket a b,rfl⟩
    · intro y _
      rw [zero_lie]
      exact T.zero_mem
    · intro x _
      rw [lie_zero]
      exact T.zero_mem
    · intro x y z _ _ _ h₁ h₂
      rw [add_lie]
      exact T.add_mem h₁ h₂
    · intro x y z _ _ _ h₁ h₂
      rw [lie_add]
      exact T.add_mem h₁ h₂
    · intro r x y _ _ h
      rw [smul_lie]
      exact T.smul_mem r h
    · intro r x y _ _ h
      rw [lie_smul]
      exact T.smul_mem r h

def paperGeneratedPureWordDot (X Y : ℕ → E) (w : PureBigradedBracketWordDot) :
    paperGeneratedPureLieDot X Y :=
  ⟨paperLiePureWordAmbientDot X Y w,Submodule.subset_span ⟨w,rfl⟩⟩

@[simp] theorem paperGeneratedPureWord_coe_dot (X Y : ℕ → E) (w : PureBigradedBracketWordDot) :
    (paperGeneratedPureWordDot X Y w : E) = paperLiePureWordAmbientDot X Y w := rfl

/-- Word algebra closure in the actual generated subtype. -/
theorem paperGeneratedPureWord_bracket_dot (X Y : ℕ → E) (a b : PureBigradedBracketWordDot) :
    paperGeneratedPureWordDot X Y (.bracket a b) =
      ⁅paperGeneratedPureWordDot X Y a,paperGeneratedPureWordDot X Y b⁆ := by
  apply Subtype.ext
  rfl

theorem paperGeneratedPureWords_bracketGuard_dot (X Y : ℕ → E) (a b : PureBigradedBracketWordDot) :
    ∃ c : PureBigradedBracketWordDot,
      paperGeneratedPureWordDot X Y c =
        ⁅paperGeneratedPureWordDot X Y a,paperGeneratedPureWordDot X Y b⁆ ∧
      bracketDegreeGuardDot pureWordDegreeDot a b c := by
  refine ⟨.bracket a b,paperGeneratedPureWord_bracket_dot X Y a b,?_⟩
  exact ⟨le_rfl,le_rfl⟩

/-- Full span holds in the generated subalgebra itself, not
necessarily in the ambient Lie algebra. This includes the zero
subalgebra. -/
theorem paperGeneratedPureWords_span_top_dot (X Y : ℕ → E) :
    Submodule.span ℝ (Set.range (paperGeneratedPureWordDot X Y)) = ⊤ := by
  let G := paperGeneratedPureLieDot X Y
  let P : Submodule ℝ G := Submodule.span ℝ (Set.range (paperGeneratedPureWordDot X Y))
  let e : G →ₗ[ℝ] E := G.toSubmodule.subtype
  have hle : Submodule.span ℝ (Set.range (paperLiePureWordAmbientDot X Y)) ≤ P.map e := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    exact ⟨paperGeneratedPureWordDot X Y w,Submodule.subset_span ⟨w,rfl⟩,rfl⟩
  change P = ⊤
  apply le_antisymm le_top
  intro x _
  have h : (x:E) ∈ Submodule.span ℝ (Set.range (paperLiePureWordAmbientDot X Y)) := x.property
  obtain ⟨z,hz,hzx⟩ := hle h
  have he : z=x := Subtype.ext hzx
  rw [← he]
  exact hz

/-- A genuine fixed linear retraction from the ambient vector
space to the generated Lie subalgebra, obtained from a complement
of that exact submodule. No metric orthogonal complement and no
full ambient rank are needed. -/
theorem paperGeneratedPureLie_retraction_exists_dot (X Y : ℕ → E) :
    ∃ q : E →ₗ[ℝ] paperGeneratedPureLieDot X Y,
      ∀ x : paperGeneratedPureLieDot X Y, q (x:E) = x := by
  let G := (paperGeneratedPureLieDot X Y).toSubmodule
  obtain ⟨Q,hQ⟩ := G.exists_isCompl
  exact ⟨G.projectionOnto Q hQ,fun x => Submodule.projectionOnto_apply_left hQ x⟩

/-- Project an actual homogeneous pure-bracket coefficient into
the corresponding degree downspan of the original generated
subalgebra's words. -/
theorem paperGeneratedPureGrade_projected_downspan_dot (X Y : ℕ → E)
    (q : E →ₗ[ℝ] paperGeneratedPureLieDot X Y)
    (hq : ∀ x : paperGeneratedPureLieDot X Y, q (x:E) = x)
    (i j : ℕ) (W : E)
    (hW : W ∈ pureBracketGradeDot paperLiePureBracketDot X Y (i,j)) :
    q W ∈ weightedDownspanDot ℝ (paperGeneratedPureWordDot X Y) pureWordDegreeDot i j := by
  let T := weightedDownspanDot ℝ (paperGeneratedPureWordDot X Y) pureWordDegreeDot i j
  have hle : pureBracketGradeDot paperLiePureBracketDot X Y (i,j) ≤ T.comap q := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    change q (paperLiePureWordAmbientDot X Y w) ∈ T
    rw [← paperGeneratedPureWord_coe_dot X Y w,hq]
    apply Submodule.subset_span
    exact ⟨w,⟨by simpa only [hw] using (le_rfl : i ≤ i),
      by simpa only [hw] using (le_rfl : j ≤ j)⟩,rfl⟩
  exact hle hW

#print axioms paperGeneratedPureWord_bracket_dot
#print axioms paperGeneratedPureWords_bracketGuard_dot
#print axioms paperGeneratedPureWords_span_top_dot
#print axioms paperGeneratedPureLie_retraction_exists_dot
#print axioms paperGeneratedPureGrade_projected_downspan_dot
end Wigner.SupplementPV.AnalyticWordControlDot

namespace Flandrin.Graph
open Wigner.SupplementPV.AnalyticWordControlDot WignerPaperISteinStreet
open scoped Matrix.Norms.Operator
attribute [local instance 2000] LieRing.ofAssociativeRing
attribute [local instance 2000] LieAlgebra.ofAssociativeAlgebra

theorem paperMatrixAd_forget_eq_lie_dot (d : ℕ) :
    forgetContinuousBracketDot (paperMatrixAdDot d) =
      (paperLiePureBracketDot : Mat d →ₗ[ℝ] Mat d →ₗ[ℝ] Mat d) := by
  ext X Y i j
  change (paperMatrixAdDot d X Y) i j = ⁅X,Y⁆ i j
  rw [paperMatrixAd_apply_dot,LieRing.of_associative_ring_bracket]

/-- The actual symmetric matrix body gives all the projected
homogeneous coefficient memberships in its own genuinely
generated Lie subalgebra, with a fixed actual retraction; no
full ambient Lie-word span is postulated. -/
theorem paperActualSymmetricMatrixBody_generatedProjection_dot {d : ℕ} (X Y : ℝ → Mat d)
    (hX : AnalyticAt ℝ X 0) (hY : AnalyticAt ℝ Y 0) (hX₀ : X 0 = 1) (hY₀ : Y 0 = 1) :
    let W := ordinaryBivariateTaylorCoeffDot (paperActualSymmetricMatrixBodyDot X Y)
    let A := fun n => W n 0
    let B := fun n => W 0 n
    ∃ q : Mat d →ₗ[ℝ] paperGeneratedPureLieDot A B,
      (∀ z : paperGeneratedPureLieDot A B,q (z:Mat d)=z) ∧
      ∀ i j : ℕ, q (W i j) ∈ weightedDownspanDot ℝ (paperGeneratedPureWordDot A B)
        pureWordDegreeDot i j := by
  dsimp only
  let W := ordinaryBivariateTaylorCoeffDot (paperActualSymmetricMatrixBodyDot X Y)
  let A := fun n => W n 0
  let B := fun n => W 0 n
  obtain ⟨q,hq⟩ := paperGeneratedPureLie_retraction_exists_dot A B
  refine ⟨q,hq,?_⟩
  intro i j
  apply paperGeneratedPureGrade_projected_downspan_dot A B q hq
  have h := paperActualSymmetricMatrixBody_bigraded_control_dot X Y hX hY hX₀ hY₀ i j
  dsimp only at h
  rw [paperMatrixAd_forget_eq_lie_dot d] at h
  exact h

#print axioms paperMatrixAd_forget_eq_lie_dot
#print axioms paperActualSymmetricMatrixBody_generatedProjection_dot
end Flandrin.Graph
