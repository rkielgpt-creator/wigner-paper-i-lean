module

public import WignerSupplementActualIntrinsicTwoAxisTruePhysicalCanonicalGramDot
public import WignerSupplementActualIntrinsicGeneratedFiniteFramesDot

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Set Filter Wigner.SupplementPV Wigner.SupplementPV.AnalyticWordControlDot
open WignerPaperISteinStreet Flandrin.Graph
open scoped Topology BigOperators

/-- A literal physical index pair and actual held generated
frame. The two enlarged scales are exactly the original
coordinatewise coarser scales divided by the one common
physical clock. No replacement dyadic index or represented
matrix group. -/
structure IntrinsicRankPhysicalFrameCaseDot {F : Type*} (δ η : F→ℝ)
    (swapped : Bool) (τ r₀ : ℝ) where
  frame : F
  r : ℝ
  i : MaskIndex
  j : MaskIndex
  flip : Bool
  hr : 0<r
  hr₀ : r≤r₀
  hδ : δ frame=paperStreetCurveCoarseScaleDot r i j swapped true/τ
  hη : η frame=paperStreetCurveCoarseScaleDot r i j swapped false/τ

variable {L I : Type*} [LieRing L] [LieAlgebra ℝ L] [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
/-- Every actual positive physical base and mask pair has a
genuine admissible maximum frame at the required enlarged
coarse scales, as long as physical r≤τρ. This follows from the
already proved uniform graded bracket/frame bound over actual
positive scales; no new sampled-rank assumption. -/
theorem intrinsicRankPhysicalFrameCase_exists_dot {m : ℕ}
    (b : Module.Basis (Fin m) ℝ L) (v : I→L) (deg : I→ℕ×ℕ) (ρ B : ℝ)
    (hFrame : ∀ δ η : ℝ,0<δ→δ≤ρ→0<η→η≤ρ→
      ∃ pick : Fin m→I,gradedIsMaxFrameDot b (gradedScaledWordDot v deg δ η) pick ∧
        (gradedFrameMatrixDot b (gradedScaledWordDot v deg δ η) pick).det≠0 ∧
        ∀ i j l : Fin m,|gradedFrameCoordDot b (gradedScaledWordDot v deg δ η) pick
          (⁅gradedScaledWordDot v deg δ η (pick i),gradedScaledWordDot v deg δ η (pick j)⁆) l|≤B)
    (swapped : Bool) {τ r₀ r : ℝ} (hτ : 0<τ) (hr : 0<r)
    (hR : r≤r₀) (hrρ : r≤τ*ρ) (i j : MaskIndex) (flip : Bool) :
    let F := PaperAdmissibleScaledFrameDot b v deg ρ B
    ∃ p : IntrinsicRankPhysicalFrameCaseDot (fun f : F=>f.δ) (fun f : F=>f.η) swapped τ r₀,
      p.r=r ∧ p.i=i ∧ p.j=j ∧ p.flip=flip := by
  let δ := paperStreetCurveCoarseScaleDot r i j swapped true/τ
  let η := paperStreetCurveCoarseScaleDot r i j swapped false/τ
  have hD := paperStreetCurveCoarseScale_pos_le_dot hr i j swapped true
  have hE := paperStreetCurveCoarseScale_pos_le_dot hr i j swapped false
  have hδ : 0<δ := div_pos hD.1 hτ
  have hη : 0<η := div_pos hE.1 hτ
  have hdρ : δ≤ρ := (div_le_iff₀ hτ).mpr (by simpa only [mul_comm ρ τ] using hD.2.trans hrρ)
  have heρ : η≤ρ := (div_le_iff₀ hτ).mpr (by simpa only [mul_comm ρ τ] using hE.2.trans hrρ)
  obtain ⟨pick,hMax,hDet,hBr⟩ := hFrame δ η hδ hdρ hη heρ
  let F : PaperAdmissibleScaledFrameDot b v deg ρ B :=
    ⟨δ,η,hδ,hdρ,hη,heρ,pick,hMax,hDet,hBr⟩
  exact ⟨⟨F,r,i,j,flip,hr,hR,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩

#print axioms intrinsicRankPhysicalFrameCase_exists_dot

end Wigner.Supplement51.Parametric
