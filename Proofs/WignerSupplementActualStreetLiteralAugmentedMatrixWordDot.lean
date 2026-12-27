module
public import WignerSupplementActualGlobalMovingWordReconstructionDot
public import WignerSupplementActualSignedWordContractedGeometricDot
public import WignerSupplementGeneralStreetReserveMotionDot
public import WignerSupplementActualCanonicalAllReserveGramUniformDot
public import Mathlib.Data.List.FinRange
public import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section

/-! Actual Street inner word in the faithful augmented matrix
representation. The complete ordered positive blocks are flattened
using the fixed canonical all-slot scalar coordinates. Every original
atom contributes Y-half, X, Y-half, and an inverse atom gives the same
reverse-palindrome order with actual inverse letters. The two actual
physical shifts are unchanged. Both mask coordinate orders are literal:
when swap=true, X carries the second center and Y-half the first. -/
noncomputable section
namespace Flandrin.Graph
open Wigner.SupplementPV Wigner.SupplementPV.AnalyticWordControlDot WignerPaperISteinStreet
open Set Matrix InverseCutoff
open scoped Matrix.Norms.Operator Topology ContDiff

variable {d : ℕ} {H : Type*} [Group H]

def paperStreetActualProductCurveDot (X Y : ℝ→H) (swap : Bool) (u : ℝ×ℝ) : H :=
  if swap then Y u.1*X u.2*Y u.1 else Y u.2*X u.1*Y u.2

theorem paperStreetActualProductCurve_swap_dot (X Y : ℝ→H) :
    paperStreetActualProductCurveDot X Y true=paperStreetActualProductCurveDot X Y false ∘ Prod.swap := by
  funext p
  rfl

def paperStreetAugmentedFirstCurveDot (ρ : H→*Mat d) (X : ℝ→H) (swap : Bool) (t : ℝ) : Mat (d+2) :=
  paperCentralAugmentedRepresentationDot ρ (X t,if swap then (0,t) else (t,0))

def paperStreetAugmentedHalfCurveDot (ρ : H→*Mat d) (Y : ℝ→H) (swap : Bool) (t : ℝ) : Mat (d+2) :=
  paperCentralAugmentedRepresentationDot ρ (Y t,if swap then (t/2,0) else (0,t/2))

theorem paperStreetAugmented_groupMul_dot (ρ : H→*Mat d) (a c : GeneralStreetSpaceDot H) :
    paperCentralAugmentedRepresentationDot ρ (generalStreetGroupMulDot a c)=
      paperCentralAugmentedRepresentationDot ρ a*paperCentralAugmentedRepresentationDot ρ c :=
  paperCentralAugmentedRepresentation_mul_dot ρ a c

theorem paperStreetAugmented_groupInv_dot (ρ : H→*Mat d) (a : GeneralStreetSpaceDot H) :
    paperCentralAugmentedRepresentationDot ρ (generalStreetGroupInvDot a)=
      (paperCentralAugmentedRepresentationDot ρ a)⁻¹ :=
  (paperCentralAugmentedRepresentation_inv_dot ρ a).2.symm

theorem paperStreetAugmented_orderedGroup_dot (ρ : H→*Mat d) (n : ℕ)
    (A : Fin n→GeneralStreetSpaceDot H) :
    paperCentralAugmentedRepresentationDot ρ (generalStreetOrderedGroupDot n A)=
      (List.ofFn (fun k=>paperCentralAugmentedRepresentationDot ρ (A k))).prod := by
  induction n with
  | zero =>
    change paperCentralAugmentedRepresentationDot ρ (1,0)=_
    rw [paperCentralAugmentedRepresentation_one_dot,List.ofFn_zero,List.prod_nil]
  | succ n ih =>
    change paperCentralAugmentedRepresentationDot ρ (generalStreetGroupMulDot (A 0)
      (generalStreetOrderedGroupDot n (fun k=>A k.succ)))=_
    rw [paperStreetAugmented_groupMul_dot,List.ofFn_succ,List.prod_cons,ih]

/-- Exact actual signed physical atom. The original inverse flag is
not a parameter reflection: our forward flag is its Boolean opposite. -/
theorem paperStreetAugmented_signedAtom_dot (ρ : H→*Mat d) (X Y : ℝ→H)
    (swap : Bool) (r : ℝ) (i : MaskIndex) (inverse : Bool) (p : ℝ×ℝ) :
    let x := if swap then (maskArgs r i p).2 else (maskArgs r i p).1
    let y := if swap then (maskArgs r i p).1 else (maskArgs r i p).2
    paperCentralAugmentedRepresentationDot ρ
      (generalStreetSignedGroupDot (paperStreetActualProductCurveDot X Y swap) r inverse i p)=
      paperSignedPureCurveDot (paperStreetAugmentedHalfCurveDot ρ Y swap) (!inverse) y *
      paperSignedPureCurveDot (paperStreetAugmentedFirstCurveDot ρ X swap) (!inverse) x *
      paperSignedPureCurveDot (paperStreetAugmentedHalfCurveDot ρ Y swap) (!inverse) y := by
  let x := if swap then (maskArgs r i p).2 else (maskArgs r i p).1
  let y := if swap then (maskArgs r i p).1 else (maskArgs r i p).2
  let U := paperStreetAugmentedHalfCurveDot ρ Y swap y
  let V := paperStreetAugmentedFirstCurveDot ρ X swap x
  let a := generalStreetAtomGroupDot (paperStreetActualProductCurveDot X Y swap) r i p
  have hA : paperCentralAugmentedRepresentationDot ρ a=U*V*U := by
    cases swap <;>
      simp only [paperCentralAugmentedRepresentationDot,paperStreetAugmentedHalfCurveDot,
        paperStreetAugmentedFirstCurveDot,U,V,a,generalStreetAtomGroupDot,
        paperStreetActualProductCurveDot,map_mul,x,y,Bool.false_eq_true,ite_false,ite_true,
        paperCentralAugmentMatrix_mul_dot] <;>
      congr 1 <;> ring
  cases inverse
  · simpa only [generalStreetSignedGroupDot,Bool.false_eq_true,ite_false,Bool.not_false,
      paperSignedPureCurveDot,ite_true,a,U,V,x,y] using hA
  · have hI := paperStreetAugmented_groupInv_dot ρ a
    rw [hA,Matrix.mul_inv_rev,Matrix.mul_inv_rev,←mul_assoc] at hI
    simpa only [generalStreetSignedGroupDot,ite_true,Bool.not_true,paperSignedPureCurveDot,
      Bool.false_eq_true,ite_false,a,U,V,x,y] using hI

section Word

variable {I : Type*}

theorem paperActualMatrixWord_append_dot (s t : List I) (Z : I→ℝ→Mat (d+2)) (p : I→ℝ) :
    paperActualMatrixWordDot (s++t) Z p=
      paperActualMatrixWordDot s Z p*paperActualMatrixWordDot t Z p := by
  induction s with
  | nil => simp only [List.nil_append,paperActualMatrixWord_nil_dot,Matrix.one_mul]
  | cons i s ih =>
    simp only [List.cons_append,paperActualMatrixWord_cons_dot,ih,mul_assoc]

theorem paperActualMatrixWord_flatten_dot (S : List (List I)) (Z : I→ℝ→Mat (d+2)) (p : I→ℝ) :
    paperActualMatrixWordDot S.flatten Z p=(S.map (fun s=>paperActualMatrixWordDot s Z p)).prod := by
  induction S with
  | nil => rfl
  | cons s S ih =>
    simp only [List.flatten_cons,paperActualMatrixWord_append_dot,List.map_cons,List.prod_cons,ih]

theorem paperActualMatrixWord_congr_values_dot (s : List I) (Z Z' : I→ℝ→Mat (d+2))
    (p p' : I→ℝ) (h : ∀ i∈s,Z i (p i)=Z' i (p' i)) :
    paperActualMatrixWordDot s Z p=paperActualMatrixWordDot s Z' p' := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    rw [paperActualMatrixWord_cons_dot,paperActualMatrixWord_cons_dot,h i (by simp),
      ih (fun j hj=>h j (List.mem_cons_of_mem _ hj))]

end Word

/-- The true indices and forward flags of the original four atoms. -/
def paperStreetBlockMaskDot (i j : MaskIndex) (k : Fin 4) : MaskIndex := ![i,j,j,i] k

def paperStreetBlockForwardDot (flip : Bool) (k : Fin 4) : Bool := ![flip,!flip,flip,!flip] k

theorem paperStreetBlockGroupFamily_literal_dot (g : ℝ×ℝ→H) (r : ℝ) (i j : MaskIndex)
    (flip : Bool) (k : Fin 4) (p : ℝ×ℝ) :
    generalStreetBlockGroupFamilyDot g r i j flip k p=
      generalStreetSignedGroupDot g r (!(paperStreetBlockForwardDot flip k)) (paperStreetBlockMaskDot i j k) p := by
  fin_cases k <;> simp [generalStreetBlockGroupFamilyDot,paperStreetBlockForwardDot,paperStreetBlockMaskDot]

/-- Scalar-slot true physical scale: canonical Bool true is first
coordinate x, unlike the original fine-axis flag (true means y). -/
def paperStreetLetterPhysicalScaleDot (r : ℝ) (i j : MaskIndex) (k : Fin 4) (first : Bool) : ℝ :=
  let m := paperStreetBlockMaskDot i j k
  if first then scale r m.1 else scale (scale r m.1) m.2

def paperStreetPhysicalMatrixLetterDot {N : ℕ} (ρ : H→*Mat d) (X Y : ℝ→H)
    (swap : Bool) (r : ℝ) (i j : MaskIndex) (flip : Bool) (k : ReserveScalarIndexDot N) : ℝ→Mat (d+2) :=
  fun t=>paperSignedPureCurveDot
    (if k.2.2 = !swap then paperStreetAugmentedFirstCurveDot ρ X swap else paperStreetAugmentedHalfCurveDot ρ Y swap)
    (paperStreetBlockForwardDot flip k.2.1)
    (paperStreetLetterPhysicalScaleDot r i j k.2.1 k.2.2*t)

def paperStreetScalarAtomWordDot {N : ℕ} (swap : Bool) (a : Fin N) (k : Fin 4) : List (ReserveScalarIndexDot N) :=
  [(a,k,swap),(a,k,!swap),(a,k,swap)]

def paperStreetScalarBlockWordDot {N : ℕ} (swap : Bool) (a : Fin N) : List (ReserveScalarIndexDot N) :=
  (List.ofFn (paperStreetScalarAtomWordDot swap a)).flatten

def paperStreetScalarInnerWordDot (N : ℕ) (swap : Bool) : List (ReserveScalarIndexDot N) :=
  (List.ofFn (fun a=>paperStreetScalarBlockWordDot swap a)).flatten

theorem paperStreetActualScalarAtomWord_eq_dot {N : ℕ} (ρ : H→*Mat d) (X Y : ℝ→H)
    (swap : Bool) (r : ℝ) (i j : MaskIndex) (flip : Bool) (a : Fin N) (k : Fin 4)
    (p : Fin N→GeneralStreetBlockParamDot) :
    paperActualMatrixWordDot (paperStreetScalarAtomWordDot swap a k)
      (paperStreetPhysicalMatrixLetterDot ρ X Y swap r i j flip) (reserveScalarCoordinatesDot N p)=
    paperCentralAugmentedRepresentationDot ρ
      (generalStreetBlockGroupFamilyDot (paperStreetActualProductCurveDot X Y swap) r i j flip k (p a k)) := by
  rw [paperStreetBlockGroupFamily_literal_dot,paperStreetAugmented_signedAtom_dot]
  cases swap <;> simp [paperStreetScalarAtomWordDot,paperActualMatrixWord_cons_dot,paperActualMatrixWord_nil_dot,
    paperStreetPhysicalMatrixLetterDot,paperStreetLetterPhysicalScaleDot,reserveScalarCoordinatesDot,
    maskArgs,mul_assoc]

theorem paperStreetActualScalarBlockWord_eq_dot {N : ℕ} (ρ : H→*Mat d) (X Y : ℝ→H)
    (swap : Bool) (r : ℝ) (i j : MaskIndex) (flip : Bool) (a : Fin N) (p : Fin N→GeneralStreetBlockParamDot) :
    paperActualMatrixWordDot (paperStreetScalarBlockWordDot swap a)
      (paperStreetPhysicalMatrixLetterDot ρ X Y swap r i j flip) (reserveScalarCoordinatesDot N p)=
    paperCentralAugmentedRepresentationDot ρ
      (generalStreetBlockWordDot (paperStreetActualProductCurveDot X Y swap) r i j flip (p a)) := by
  rw [paperStreetScalarBlockWordDot,paperActualMatrixWord_flatten_dot,List.map_ofFn,
    generalStreetBlockWordDot,paperStreetAugmented_orderedGroup_dot]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext k
  exact paperStreetActualScalarAtomWord_eq_dot ρ X Y swap r i j flip a k p

theorem paperStreetActualScalarInnerWord_eq_dot {N : ℕ} (ρ : H→*Mat d) (X Y : ℝ→H)
    (swap : Bool) (r : ℝ) (i j : MaskIndex) (flip : Bool) (p : Fin N→GeneralStreetBlockParamDot) :
    paperActualMatrixWordDot (paperStreetScalarInnerWordDot N swap)
      (paperStreetPhysicalMatrixLetterDot ρ X Y swap r i j flip) (reserveScalarCoordinatesDot N p)=
    paperCentralAugmentedRepresentationDot ρ
      (generalStreetInnerWordDot (paperStreetActualProductCurveDot X Y swap) r i j flip N p) := by
  rw [paperStreetScalarInnerWordDot,paperActualMatrixWord_flatten_dot,List.map_ofFn,
    generalStreetInnerWordDot,paperStreetAugmented_orderedGroup_dot]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext k
  exact paperStreetActualScalarBlockWord_eq_dot ρ X Y swap r i j flip k p

/-- Actual normalized inner letter, contracted relative to the
larger coarse physical scale in its own axis and the common
enlargement τ. No argument is added or replaced by a gap index. -/
def paperStreetNormalizedMatrixLetterDot {N : ℕ} (ρ : H→*Mat d) (X Y : ℝ→H)
    (swap : Bool) (r δc ηc τ : ℝ) (i j : MaskIndex) (flip : Bool) (k : ReserveScalarIndexDot N) : ℝ→Mat (d+2) :=
  let C := if k.2.2 = !swap then δc else ηc
  let a := paperStreetLetterPhysicalScaleDot r i j k.2.1 k.2.2/C
  let F := if k.2.2 = !swap then paperStreetAugmentedFirstCurveDot ρ X swap else paperStreetAugmentedHalfCurveDot ρ Y swap
  fun t=>paperSignedPureCurveDot (fun u=>F ((C/τ)*u)) (paperStreetBlockForwardDot flip k.2.1) (a*t)

theorem paperStreetNormalizedMatrixLetter_eq_dot {N : ℕ} (ρ : H→*Mat d) (X Y : ℝ→H)
    (swap : Bool) (r δc ηc τ : ℝ) (i j : MaskIndex) (flip : Bool) (k : ReserveScalarIndexDot N) (t : ℝ)
    (hτ : 0<τ) (hδ : 0<δc) (hη : 0<ηc) :
    paperStreetNormalizedMatrixLetterDot ρ X Y swap r δc ηc τ i j flip k (τ*t)=
      paperStreetPhysicalMatrixLetterDot ρ X Y swap r i j flip k t := by
  let C := if k.2.2 = !swap then δc else ηc
  let s := paperStreetLetterPhysicalScaleDot r i j k.2.1 k.2.2
  have hC : 0<C := by dsimp [C]; split <;> assumption
  have hArg : (C/τ)*((s/C)*(τ*t))=s*t := by
    rw [show (s/C)*(τ*t)=τ*(s/C)*t by ring]
    exact paperEnlargedFrame_fine_argument_dot τ C s t hτ hC
  let F := if k.2.2 = !swap then paperStreetAugmentedFirstCurveDot ρ X swap else paperStreetAugmentedHalfCurveDot ρ Y swap
  change paperSignedPureCurveDot (fun u=>F ((C/τ)*u)) (paperStreetBlockForwardDot flip k.2.1)
    ((s/C)*(τ*t))=paperSignedPureCurveDot F (paperStreetBlockForwardDot flip k.2.1) (s*t)
  cases h : paperStreetBlockForwardDot flip k.2.1 <;>
    simp only [paperSignedPureCurveDot,Bool.false_eq_true,ite_false,ite_true,hArg]

/-- Exact whole true inner word expressed in the enlarged frame
with the common scalar coordinate dilation τ. -/
theorem paperStreetActualNormalizedInnerWord_eq_dot {N : ℕ} (ρ : H→*Mat d) (X Y : ℝ→H)
    (swap : Bool) (r δc ηc τ : ℝ) (i j : MaskIndex) (flip : Bool) (p : Fin N→GeneralStreetBlockParamDot)
    (hτ : 0<τ) (hδ : 0<δc) (hη : 0<ηc) :
    paperActualMatrixWordDot (paperStreetScalarInnerWordDot N swap)
      (paperStreetNormalizedMatrixLetterDot ρ X Y swap r δc ηc τ i j flip) (τ • reserveScalarCoordinatesDot N p)=
    paperCentralAugmentedRepresentationDot ρ
      (generalStreetInnerWordDot (paperStreetActualProductCurveDot X Y swap) r i j flip N p) := by
  rw [←paperStreetActualScalarInnerWord_eq_dot ρ X Y swap r i j flip p]
  apply paperActualMatrixWord_congr_values_dot
  intro k _
  change paperStreetNormalizedMatrixLetterDot ρ X Y swap r δc ηc τ i j flip k
    (τ*reserveScalarCoordinatesDot N p k)=_
  exact paperStreetNormalizedMatrixLetter_eq_dot ρ X Y swap r δc ηc τ i j flip k
    (reserveScalarCoordinatesDot N p k) hτ hδ hη

#print axioms paperStreetActualProductCurve_swap_dot
#print axioms paperStreetAugmented_groupMul_dot
#print axioms paperStreetAugmented_groupInv_dot
#print axioms paperStreetAugmented_orderedGroup_dot
#print axioms paperStreetAugmented_signedAtom_dot
#print axioms paperActualMatrixWord_append_dot
#print axioms paperActualMatrixWord_flatten_dot
#print axioms paperActualMatrixWord_congr_values_dot
#print axioms paperStreetBlockGroupFamily_literal_dot
#print axioms paperStreetActualScalarAtomWord_eq_dot
#print axioms paperStreetActualScalarBlockWord_eq_dot
#print axioms paperStreetActualScalarInnerWord_eq_dot
#print axioms paperStreetNormalizedMatrixLetter_eq_dot
#print axioms paperStreetActualNormalizedInnerWord_eq_dot
end Flandrin.Graph
