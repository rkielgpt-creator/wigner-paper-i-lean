module
public import WignerSupplementActualStreetOrderAwareScaleDataDot

@[expose] public section

/-! Literal signed reserve motion in the same augmented matrix
representation, both coordinate orders. The frozen suffix
contains exactly the three remaining signed atoms, so its true
inverse conjugation costs at most M^9 in the selected frame.
The moving first atom retains the actual fine-axis ratio. -/
noncomputable section
namespace Flandrin.Graph
open Wigner.SupplementPV Wigner.SupplementPV.AnalyticWordControlDot WignerPaperISteinStreet
open Set Matrix InverseCutoff Metric
open scoped Matrix.Norms.Operator Topology ContDiff
attribute [local instance 2000] LieRing.ofAssociativeRing
attribute [local instance 2000] LieAlgebra.ofAssociativeAlgebra

variable {d : ℕ} {H : Type*} [Group H]

theorem paperStreetActualReserveAtom_matrix_eq_dot (ρ : H→*Mat d) (X Y : ℝ→H)
    (swap axis : Bool) (r : ℝ) (i : MaskIndex) (flip : Bool) (z t s : ℝ) :
    paperCentralAugmentedRepresentationDot ρ
      (generalStreetReserveAtomDot (paperStreetActualProductCurveDot X Y swap) r i flip axis z (s*t))=
    paperPhysicalSymmetricReserveAtomDot (paperStreetAugmentedFirstCurveDot ρ X swap)
      (paperStreetAugmentedHalfCurveDot ρ Y swap)
      (paperStreetCurvePhysicalScaleDot r i swap true) (paperStreetCurvePhysicalScaleDot r i swap false)
      z t (if swap then !axis else axis) flip s := by
  rw [generalStreetReserveAtomDot,paperStreetAugmented_signedAtom_dot]
  cases swap <;> cases axis <;> cases flip <;>
    simp [paperPhysicalSymmetricReserveAtomDot,paperSignedSymmetricAffineAtomDot,
      paperSignedPureCurveDot,paperStreetCurvePhysicalScaleDot,paperStreetCurveAxisDot,
      generalStreetAxisScaleDot,reserveFinePairDot,maskArgs,Matrix.mul_inv_rev,mul_assoc,
      mul_left_comm,mul_comm]

theorem paperStreetActualReserveMotion_matrix_eq_dot (ρ : H→*Mat d) (X Y : ℝ→H)
    (swap axis : Bool) (r : ℝ) (i j : MaskIndex) (flip : Bool)
    (z : ReservedOtherParamDot) (t : ℝ) :
    let A := paperPhysicalSymmetricReserveAtomDot (paperStreetAugmentedFirstCurveDot ρ X swap)
      (paperStreetAugmentedHalfCurveDot ρ Y swap)
      (paperStreetCurvePhysicalScaleDot r i swap true) (paperStreetCurvePhysicalScaleDot r i swap false)
      z.2 t (if swap then !axis else axis) flip
    let B := paperCentralAugmentedRepresentationDot ρ
      (generalStreetReserveSuffixDot (paperStreetActualProductCurveDot X Y swap) r i j flip z.1)
    (fun s=>paperCentralAugmentedRepresentationDot ρ
      (generalStreetActualReserveMotionDot (paperStreetActualProductCurveDot X Y swap) r i j flip axis z t s))=
      (fun s=>B⁻¹*(A 0)⁻¹*A s*B) := by
  dsimp only
  funext s
  have hZero := paperStreetActualReserveAtom_matrix_eq_dot ρ X Y swap axis r i flip z.2 t 0
  simp only [zero_mul] at hZero
  rw [generalStreetActualReserveMotionDot,generalStreetReserveMotionDot]
  simp only [paperStreetAugmented_groupMul_dot,paperStreetAugmented_groupInv_dot,
    hZero,paperStreetActualReserveAtom_matrix_eq_dot,mul_assoc]

/-- At a fixed physical atom, both of its original physical
parameters are at most three. Actual half-letter local data in the
same enlarged frame imply the true unit, inverse-conjugation
preservation and M³ normalized inverse-adjoint estimate. -/
theorem paperStreetActualFrozenAtom_leftAdjBound_dot {n : ℕ}
    (ρ : H→*Mat d) (X Y : ℝ→H) (swap : Bool) (r : ℝ) (i : MaskIndex) (inverse : Bool)
    (p : ℝ×ℝ) (G : LieSubalgebra ℝ (Mat (d+2))) (b : Module.Basis (Fin n) ℝ G)
    (q : Mat (d+2)→ₗ[ℝ] G) (hq : ∀ a : G,q (a:Mat (d+2))=a)
    (δc ηc τ R M : ℝ) (hτ : 0<τ) (hδc : 0<δc) (hηc : 0<ηc)
    (hδf : 0<paperStreetCurvePhysicalScaleDot r i swap true ∧
      paperStreetCurvePhysicalScaleDot r i swap true≤δc)
    (hηf : 0<paperStreetCurvePhysicalScaleDot r i swap false ∧
      paperStreetCurvePhysicalScaleDot r i swap false≤ηc)
    (hR : 3*τ<R) (hM : 1≤M) (hp : |p.1|≤3 ∧ |p.2|≤3)
    (hData : PaperSignedLeftAtomBoundDot G (fun _ : Bool=>b) q
      (paperActualSelectedHalfCurveDot (paperStreetAugmentedFirstCurveDot ρ X swap)
        (paperStreetAugmentedHalfCurveDot ρ Y swap) (δc/τ) (ηc/τ)) (Ioo (-R) R) M)
    (s : ℝ) :
    let A := paperCentralAugmentedRepresentationDot ρ
      (generalStreetSignedGroupDot (paperStreetActualProductCurveDot X Y swap) r inverse i p)
    IsUnit A ∧ (∀ w∈G,A⁻¹*w*A∈G) ∧
      ‖paperActualBasisAdjointDot G b q (fun _ : ℝ=>A) s‖≤M^3 := by
  let U := paperStreetAugmentedFirstCurveDot ρ X swap
  let V := paperStreetAugmentedHalfCurveDot ρ Y swap
  let δf := paperStreetCurvePhysicalScaleDot r i swap true
  let ηf := paperStreetCurvePhysicalScaleDot r i swap false
  let x := if swap then p.2 else p.1
  let y := if swap then p.1 else p.2
  let cx := τ*(δf/δc)*x
  let cy := τ*(ηf/ηc)*y
  let Z := paperActualSelectedHalfCurveDot U V (δc/τ) (ηc/τ)
  let A := paperCentralAugmentedRepresentationDot ρ
    (generalStreetSignedGroupDot (paperStreetActualProductCurveDot X Y swap) r inverse i p)
  have hx : |x|≤3 := by cases swap <;> simp [x,hp.1,hp.2]
  have hy : |y|≤3 := by cases swap <;> simp [y,hp.1,hp.2]
  have hδ : 0≤δf/δc ∧ δf/δc≤1 := ⟨(div_pos hδf.1 hδc).le,(div_le_one hδc).mpr hδf.2⟩
  have hη : 0≤ηf/ηc ∧ ηf/ηc≤1 := ⟨(div_pos hηf.1 hηc).le,(div_le_one hηc).mpr hηf.2⟩
  have hcx : cx∈Ioo (-R) R := by
    simpa only [cx,mul_one] using
      paperEnlargedFrame_fine_path_argument_three_dot τ R (δf/δc) x 1 hτ hR hδ hx (by simp)
  have hcy : cy∈Ioo (-R) R := by
    simpa only [cy,mul_one] using
      paperEnlargedFrame_fine_path_argument_three_dot τ R (ηf/ηc) y 1 hτ hR hη hy (by simp)
  have hXarg : (if swap then (maskArgs r i p).2 else (maskArgs r i p).1)=δf*x := by
    cases swap <;> rfl
  have hYarg : (if swap then (maskArgs r i p).1 else (maskArgs r i p).2)=ηf*y := by
    cases swap <;> rfl
  have hX : Z true cx=U (δf*x) :=
    congrArg U (paperEnlargedFrame_fine_argument_dot τ δc δf x hτ hδc)
  have hY : Z false cy=V (ηf*y) :=
    congrArg V (paperEnlargedFrame_fine_argument_dot τ ηc ηf y hτ hηc)
  have hEq : (fun _ : ℝ=>A)=paperSignedSymmetricAffineAtomDot (Z true) (Z false) (!inverse) cx 0 cy 0 := by
    funext u
    dsimp only [A]
    rw [paperStreetAugmented_signedAtom_dot,hXarg,hYarg]
    cases inverse <;>
      simp [paperSignedSymmetricAffineAtomDot,paperSignedPureCurveDot,hX,hY,U,V,
        Matrix.mul_inv_rev,mul_assoc]
  have ha := paperActualSignedSymmetricAffineAtom_speed_dot G (fun _ : Bool=>b) q hq Z
    (Ioo (-R) R) M hM hData true false rfl (!inverse) cx 0 cy 0 s
    (by simpa only [zero_mul,add_zero] using hcx) (by simpa only [zero_mul,add_zero] using hcy)
  rw [←hEq] at ha
  exact ⟨ha.2.1,fun w hw=>by simpa only [paperMatrixAdjoint_apply_dot] using ha.2.2.2.1 w hw,
    ha.2.2.2.2.1⟩

/-- Exact three original frozen atoms have total adjoint cost
M^9. The word remains ordered and each sign is actual inversion. -/
theorem paperStreetActualFrozenSuffix_leftAdjBound_dot {n : ℕ}
    (ρ : H→*Mat d) (X Y : ℝ→H) (swap : Bool) (r : ℝ) (hr : 0<r)
    (i j : MaskIndex) (flip : Bool) (p : Fin 3→ℝ×ℝ)
    (G : LieSubalgebra ℝ (Mat (d+2))) (b : Module.Basis (Fin n) ℝ G)
    (q : Mat (d+2)→ₗ[ℝ] G) (hq : ∀ a : G,q (a:Mat (d+2))=a)
    (τ R M : ℝ) (hτ : 0<τ) (hR : 3*τ<R) (hM : 1≤M)
    (hp : ∀ k,|(p k).1|≤3 ∧ |(p k).2|≤3)
    (hData : PaperSignedLeftAtomBoundDot G (fun _ : Bool=>b) q
      (paperActualSelectedHalfCurveDot (paperStreetAugmentedFirstCurveDot ρ X swap)
        (paperStreetAugmentedHalfCurveDot ρ Y swap)
        (paperStreetCurveCoarseScaleDot r i j swap true/τ)
        (paperStreetCurveCoarseScaleDot r i j swap false/τ)) (Ioo (-R) R) M)
    (s : ℝ) :
    let B := paperCentralAugmentedRepresentationDot ρ
      (generalStreetReserveSuffixDot (paperStreetActualProductCurveDot X Y swap) r i j flip p)
    IsUnit B ∧ (∀ w∈G,B⁻¹*w*B∈G) ∧
      ‖paperActualBasisAdjointDot G b q (fun _ : ℝ=>B) s‖≤M^9 := by
  let g := paperStreetActualProductCurveDot X Y swap
  let δc := paperStreetCurveCoarseScaleDot r i j swap true
  let ηc := paperStreetCurveCoarseScaleDot r i j swap false
  have hδc := (paperStreetCurveCoarseScale_pos_le_dot hr i j swap true).1
  have hηc := (paperStreetCurveCoarseScale_pos_le_dot hr i j swap false).1
  let a := fun k : Fin 3=>paperCentralAugmentedRepresentationDot ρ
    (generalStreetBlockGroupFamilyDot g r i j flip k.succ (p k))
  let Z := fun k : Fin 3 => fun _ : ℝ=>a k
  have hAtom (k : Fin 3) : IsUnit (a k) ∧ (∀ w∈G,(a k)⁻¹*w*a k∈G) ∧
      ‖paperActualBasisAdjointDot G b q (Z k) s‖≤M^3 := by
    let m := paperStreetBlockMaskDot i j k.succ
    have hm : m=i ∨ m=j := by fin_cases k <;> simp [m,paperStreetBlockMaskDot]
    have hScale (first : Bool) : 0<paperStreetCurvePhysicalScaleDot r m swap first ∧
        paperStreetCurvePhysicalScaleDot r m swap first≤paperStreetCurveCoarseScaleDot r i j swap first := by
      refine ⟨(paperStreetCurvePhysicalScale_pos_le_dot hr m swap first).1,?_⟩
      rcases hm with h|h
      · rw [h]; exact le_max_left _ _
      · rw [h]; exact le_max_right _ _
    have ha := paperStreetActualFrozenAtom_leftAdjBound_dot ρ X Y swap r m
      (!(paperStreetBlockForwardDot flip k.succ)) (p k) G b q hq δc ηc τ R M
      hτ hδc hηc (hScale true) (hScale false) hR hM (hp k) hData s
    simpa only [a,Z,g,m,paperStreetBlockGroupFamily_literal_dot] using ha
  let L : List (Fin 3) := [0,1,2]
  have hZ₀ (k : Fin 3) : paperMatrixLeftBodyDot (Z k) s=0 := by
    have h : deriv (Z k) s = 0 := (hasDerivAt_const s (a k)).deriv
    rw [paperMatrixLeftBodyDot,h,mul_zero]
  have hM3 : 1≤M^3 := by
    simpa only [pow_zero] using (pow_le_pow_right₀ hM (Nat.zero_le 3))
  have ha := paperActualMatrixTimeWord_normalized_bounds_dot G b q hq L Z s (M^3) hM3 (fun _=>0)
    (fun k _=>differentiableAt_const _)
    (fun k _=>(hAtom k).1)
    (fun k _=>by rw [hZ₀]; exact G.zero_mem)
    (fun k _ w hw=>by simpa only [paperMatrixAdjoint_apply_dot,Z] using (hAtom k).2.1 w hw)
    (fun k _=>(hAtom k).2.2)
    (fun k _=>by rw [hZ₀,map_zero,norm_zero]; exact ⟨le_refl _,le_refl _⟩)
  let B := paperCentralAugmentedRepresentationDot ρ (generalStreetReserveSuffixDot g r i j flip p)
  have hEq : paperActualMatrixTimeWordDot L Z = fun _=>B := by
    funext u
    simp [B,generalStreetReserveSuffixDot,paperStreetAugmented_orderedGroup_dot,
      L,Z,a,List.ofFn_succ,paperActualMatrixTimeWord_cons_dot,paperActualMatrixTimeWord_nil_dot]
  rw [hEq] at ha
  refine ⟨ha.2.1,fun w hw=>by simpa only [paperMatrixAdjoint_apply_dot] using ha.2.2.2.1 w hw,?_⟩
  simpa only [L,List.length_cons,List.length_nil,←pow_mul] using ha.2.2.2.2.1

#print axioms paperStreetActualReserveAtom_matrix_eq_dot
#print axioms paperStreetActualReserveMotion_matrix_eq_dot
#print axioms paperStreetActualFrozenAtom_leftAdjBound_dot
#print axioms paperStreetActualFrozenSuffix_leftAdjBound_dot
end Flandrin.Graph
