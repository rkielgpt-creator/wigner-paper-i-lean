module
public import WignerSupplementActualIntrinsicOrderedWordRightColumnsDot
public import WignerSupplementActualIntrinsicTwoCenterProductChartDot
public import WignerSupplementActualStreetOrderAwareScaleDataDot

@[expose] public section

/-! Literal physical two-axis signed reserve word in the true
augmented intrinsic group, with exactly the author's mask
indices, block signs and scalar coordinate order. The existing
Jia physical layout is reused; the two occurrences of the
half Y scalar index remain in the literal word. The true
normalized word uses enlarged coarse scales and one common
positive τ scalar-argument contraction. -/
noncomputable section
namespace Wigner.Supplement51.Parametric
open Wigner.SupplementPV Wigner.SupplementPV.AnalyticWordControlDot Flandrin.Graph WignerPaperISteinStreet
open Set Filter
open scoped Topology BigOperators

variable {G : Type*} [Group G]

theorem intrinsicStreetAugmented_orderedGroup_dot (n : ℕ) (A : Fin n→GeneralStreetSpaceDot G) :
    intrinsicStreetAugmentDot (generalStreetOrderedGroupDot n A)=
      (List.ofFn (fun k=>intrinsicStreetAugmentDot (A k))).prod := by
  induction n with
  | zero =>
    change intrinsicStreetAugmentDot (generalStreetGroupOneDot : GeneralStreetSpaceDot G)=_
    rw [intrinsicStreetAugment_one_dot,List.ofFn_zero,List.prod_nil]
  | succ n ih =>
    change intrinsicStreetAugmentDot (generalStreetGroupMulDot (A 0)
      (generalStreetOrderedGroupDot n (fun k=>A k.succ)))=_
    rw [intrinsicStreetAugment_mul_dot,List.ofFn_succ,List.prod_cons,ih]

/-- True signed original augmented atom. The inverse of the
palindromic YXY group product reverses and inverts its three
letters, hence has the same YXY type order with inverse flags.
There is NO reflection of the physical parameters. -/
theorem intrinsicStreetAugmented_signedAtom_dot (X Y : ℝ→G) (swapped : Bool)
    (r : ℝ) (i : MaskIndex) (inverse : Bool) (p : ℝ×ℝ) :
    let x := if swapped then (maskArgs r i p).2 else (maskArgs r i p).1
    let y := if swapped then (maskArgs r i p).1 else (maskArgs r i p).2
    intrinsicStreetAugmentDot
      (generalStreetSignedGroupDot (paperStreetActualProductCurveDot X Y swapped) r inverse i p)=
      intrinsicContractedSignedCurveDot (intrinsicStreetAugmentedHalfCurveDot Y swapped) (!inverse) 1 y *
      intrinsicContractedSignedCurveDot (intrinsicStreetAugmentedFirstCurveDot X swapped) (!inverse) 1 x *
      intrinsicContractedSignedCurveDot (intrinsicStreetAugmentedHalfCurveDot Y swapped) (!inverse) 1 y := by
  let x := if swapped then (maskArgs r i p).2 else (maskArgs r i p).1
  let y := if swapped then (maskArgs r i p).1 else (maskArgs r i p).2
  let U := intrinsicStreetAugmentedHalfCurveDot Y swapped y
  let V := intrinsicStreetAugmentedFirstCurveDot X swapped x
  let A := generalStreetAtomGroupDot (paperStreetActualProductCurveDot X Y swapped) r i p
  have hA : intrinsicStreetAugmentDot A=U*V*U :=
    (intrinsicStreetAugmentedSymmetricProduct_eq_dot X Y swapped (maskArgs r i p)).symm
  cases inverse
  · simpa only [generalStreetSignedGroupDot,Bool.false_eq_true,ite_false,Bool.not_false,
      intrinsicContractedSignedCurveDot,ite_true,one_mul,A,U,V,x,y] using hA
  · have hI := intrinsicStreetAugment_inv_dot A
    rw [hA,mul_inv_rev,mul_inv_rev,←mul_assoc] at hI
    simpa only [generalStreetSignedGroupDot,ite_true,Bool.not_true,Bool.false_eq_true,
      intrinsicContractedSignedCurveDot,ite_false,one_mul,A,U,V,x,y] using hI

/-- Actual physical scalar letter: canonical Bool true is
physical first coordinate, while the normalized first curve
choice uses the order-aware X label from the existing layout. -/
def intrinsicStreetPhysicalGroupLetterDot {N : ℕ} (X Y : ℝ→G) (swapped : Bool)
    (r : ℝ) (i j : MaskIndex) (flip : Bool) (k : ReserveScalarIndexDot N) :
    ℝ→IntrinsicStreetAugmentedGroupDot G :=
  intrinsicContractedSignedCurveDot
    (if paperStreetScalarIsXDot swapped k.2.2 then intrinsicStreetAugmentedFirstCurveDot X swapped
      else intrinsicStreetAugmentedHalfCurveDot Y swapped)
    (paperStreetBlockForwardDot flip k.2.1)
    (paperStreetLetterPhysicalScaleDot r i j k.2.1 k.2.2)

theorem intrinsicStreetActualScalarAtomWord_eq_dot {N : ℕ} (X Y : ℝ→G)
    (swapped : Bool) (r : ℝ) (i j : MaskIndex) (flip : Bool) (a : Fin N) (k : Fin 4)
    (p : Fin N→GeneralStreetBlockParamDot) :
    intrinsicActualOrderedWordDot (intrinsicStreetPhysicalGroupLetterDot X Y swapped r i j flip)
      (paperStreetScalarAtomWordDot swapped a k) (reserveScalarCoordinatesDot N p)=
      intrinsicStreetAugmentDot
        (generalStreetBlockGroupFamilyDot (paperStreetActualProductCurveDot X Y swapped) r i j flip k (p a k)) := by
  -- The ordered-word lemmas carry unused topology parameters. Their group
  -- identities apply here for arbitrary G by using the discrete topology locally.
  let : TopologicalSpace G := ⊥
  let : DiscreteTopology G := ⟨rfl⟩
  rw [paperStreetBlockGroupFamily_literal_dot,intrinsicStreetAugmented_signedAtom_dot]
  cases swapped <;> cases h : paperStreetBlockForwardDot flip k <;>
    simp [paperStreetScalarAtomWordDot,intrinsicActualOrderedWord_cons_dot,
      intrinsicActualOrderedWord_nil_dot,intrinsicStreetPhysicalGroupLetterDot,
      intrinsicContractedSignedCurveDot,paperStreetScalarIsXDot,paperStreetLetterPhysicalScaleDot,
      reserveScalarCoordinatesDot,maskArgs,h,mul_assoc]

theorem intrinsicStreetActualScalarBlockWord_eq_dot {N : ℕ} (X Y : ℝ→G)
    (swapped : Bool) (r : ℝ) (i j : MaskIndex) (flip : Bool) (a : Fin N)
    (p : Fin N→GeneralStreetBlockParamDot) :
    intrinsicActualOrderedWordDot (intrinsicStreetPhysicalGroupLetterDot X Y swapped r i j flip)
      (paperStreetScalarBlockWordDot swapped a) (reserveScalarCoordinatesDot N p)=
      intrinsicStreetAugmentDot
        (generalStreetBlockWordDot (paperStreetActualProductCurveDot X Y swapped) r i j flip (p a)) := by
  let : TopologicalSpace G := ⊥
  let : DiscreteTopology G := ⟨rfl⟩
  rw [paperStreetScalarBlockWordDot,intrinsicActualOrderedWord_flatten_dot,List.map_ofFn,
    generalStreetBlockWordDot,intrinsicStreetAugmented_orderedGroup_dot]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext k
  exact intrinsicStreetActualScalarAtomWord_eq_dot X Y swapped r i j flip a k p

theorem intrinsicStreetActualScalarInnerWord_eq_dot {N : ℕ} (X Y : ℝ→G)
    (swapped : Bool) (r : ℝ) (i j : MaskIndex) (flip : Bool) (p : Fin N→GeneralStreetBlockParamDot) :
    intrinsicActualOrderedWordDot (intrinsicStreetPhysicalGroupLetterDot X Y swapped r i j flip)
      (paperStreetScalarInnerWordDot N swapped) (reserveScalarCoordinatesDot N p)=
      intrinsicStreetAugmentDot
        (generalStreetInnerWordDot (paperStreetActualProductCurveDot X Y swapped) r i j flip N p) := by
  let : TopologicalSpace G := ⊥
  let : DiscreteTopology G := ⟨rfl⟩
  rw [paperStreetScalarInnerWordDot,intrinsicActualOrderedWord_flatten_dot,List.map_ofFn,
    generalStreetInnerWordDot,intrinsicStreetAugmented_orderedGroup_dot]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext k
  exact intrinsicStreetActualScalarBlockWord_eq_dot X Y swapped r i j flip k p

/-- True contracted signed scalar letters in the same enlarged
basis scales δc/τ,ηc/τ. The actual fine/coarse ratio is always
in [0,1]; the remaining τ argument is applied to the independent
canonical scalar slots by the existing literal affine map. -/
def intrinsicStreetNormalizedGroupLetterDot {N : ℕ} (X Y : ℝ→G) (swapped : Bool)
    (r τ : ℝ) (i j : MaskIndex) (flip : Bool) (k : ReserveScalarIndexDot N) :
    ℝ→IntrinsicStreetAugmentedGroupDot G :=
  intrinsicContractedSignedCurveDot
    (intrinsicSelectedHalfCurveDot (intrinsicStreetAugmentedFirstCurveDot X swapped)
      (intrinsicStreetAugmentedHalfCurveDot Y swapped)
      (paperStreetCurveCoarseScaleDot r i j swapped true/τ)
      (paperStreetCurveCoarseScaleDot r i j swapped false/τ)
      (paperStreetScalarIsXDot swapped k.2.2))
    (paperStreetBlockForwardDot flip k.2.1)
    (paperStreetNormalizedLetterRatioDot r i j swapped k)

theorem intrinsicStreetNormalizedGroupLetter_eq_dot {N : ℕ} (X Y : ℝ→G)
    (swapped : Bool) {r τ : ℝ} (hr : 0<r) (hτ : 0<τ)
    (i j : MaskIndex) (flip : Bool) (k : ReserveScalarIndexDot N) (t : ℝ) :
    intrinsicStreetNormalizedGroupLetterDot X Y swapped r τ i j flip k (τ*t)=
      intrinsicStreetPhysicalGroupLetterDot X Y swapped r i j flip k t := by
  let b := paperStreetScalarIsXDot swapped k.2.2
  let C := paperStreetCurveCoarseScaleDot r i j swapped b
  let s := paperStreetLetterPhysicalScaleDot r i j k.2.1 k.2.2
  let F := if b then intrinsicStreetAugmentedFirstCurveDot X swapped
    else intrinsicStreetAugmentedHalfCurveDot Y swapped
  have hC : 0<C := (paperStreetCurveCoarseScale_pos_le_dot hr i j swapped b).1
  have hArg : (C/τ)*((s/C)*(τ*t))=s*t := by field_simp [hC.ne',hτ.ne']
  have hZ :
      intrinsicSelectedHalfCurveDot (intrinsicStreetAugmentedFirstCurveDot X swapped)
        (intrinsicStreetAugmentedHalfCurveDot Y swapped)
        (paperStreetCurveCoarseScaleDot r i j swapped true/τ)
        (paperStreetCurveCoarseScaleDot r i j swapped false/τ) b=
      (fun u=>F ((C/τ)*u)) := by
    dsimp only [F, C]
    cases b <;> rfl
  change intrinsicContractedSignedCurveDot
    (intrinsicSelectedHalfCurveDot (intrinsicStreetAugmentedFirstCurveDot X swapped)
        (intrinsicStreetAugmentedHalfCurveDot Y swapped)
        (paperStreetCurveCoarseScaleDot r i j swapped true/τ)
        (paperStreetCurveCoarseScaleDot r i j swapped false/τ) b)
      (paperStreetBlockForwardDot flip k.2.1) (s/C) (τ*t)=
    intrinsicContractedSignedCurveDot F (paperStreetBlockForwardDot flip k.2.1) s t
  rw [hZ]
  cases paperStreetBlockForwardDot flip k.2.1 <;>
    simp only [intrinsicContractedSignedCurveDot,Bool.false_eq_true,ite_false,ite_true,hArg]

/-- Exact full literal normalized group word. The single τ
clock is applied to the full actual canonical scalar array,
not to a relabeled or duplicated coordinate family. -/
theorem intrinsicStreetActualNormalizedInnerWord_eq_dot {N : ℕ} (X Y : ℝ→G)
    (swapped : Bool) {r τ : ℝ} (hr : 0<r) (hτ : 0<τ)
    (i j : MaskIndex) (flip : Bool) (p : Fin N→GeneralStreetBlockParamDot) :
    intrinsicActualOrderedWordDot (intrinsicStreetNormalizedGroupLetterDot X Y swapped r τ i j flip)
      (paperStreetScalarInnerWordDot N swapped) (τ • reserveScalarCoordinatesDot N p)=
      intrinsicStreetAugmentDot
        (generalStreetInnerWordDot (paperStreetActualProductCurveDot X Y swapped) r i j flip N p) := by
  rw [←intrinsicStreetActualScalarInnerWord_eq_dot X Y swapped r i j flip p]
  let : TopologicalSpace G := ⊥
  let : DiscreteTopology G := ⟨rfl⟩
  apply intrinsicActualOrderedWord_congr_dot
  intro k _
  change intrinsicStreetNormalizedGroupLetterDot X Y swapped r τ i j flip k
    (τ*reserveScalarCoordinatesDot N p k)=_
  exact intrinsicStreetNormalizedGroupLetter_eq_dot X Y swapped hr hτ i j flip k
    (reserveScalarCoordinatesDot N p k)

#print axioms intrinsicStreetAugmented_orderedGroup_dot
#print axioms intrinsicStreetAugmented_signedAtom_dot
#print axioms intrinsicStreetActualScalarAtomWord_eq_dot
#print axioms intrinsicStreetActualScalarBlockWord_eq_dot
#print axioms intrinsicStreetActualScalarInnerWord_eq_dot
#print axioms intrinsicStreetNormalizedGroupLetter_eq_dot
#print axioms intrinsicStreetActualNormalizedInnerWord_eq_dot
end Wigner.Supplement51.Parametric
