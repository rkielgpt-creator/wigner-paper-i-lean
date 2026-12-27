module
public import WignerSupplementActualOrderedSampledReserveEmbeddingDot

@[expose] public section

/-! The actual sampled original parameter point belongs to
a finite set of literal slot patterns. The case only records
which of the same two physical mask indices is coarser in
each coordinate and the actual inverse order flag. It never
transposes triangular mask indices or changes scale values.
For a fixed physical order and fixed mesh the original sample
point, indeed the entire affine sample map and its directions,
are identical throughout one case. -/
noncomputable section
namespace Wigner.SupplementPV
open WignerPaperISteinStreet Wigner.SupplementPV.AnalyticWordControlDot Flandrin.Graph

abbrev SampledReserveCoarseCaseDot := Bool×Bool×Bool

/-- True first and second physical coordinate comparisons.
A tie chooses i, exactly as the original sampledReserveSlotDot.
The third flag is the actual positive-block flip. -/
def sampledReserveCoarseCaseDot (r : ℝ) (i j : MaskIndex) (flip : Bool) :
    SampledReserveCoarseCaseDot :=
  (decide (generalStreetAxisScaleDot false r j≤generalStreetAxisScaleDot false r i),
    decide (generalStreetAxisScaleDot true r j≤generalStreetAxisScaleDot true r i),flip)

private theorem sampledReserveDecide_iff_dot {p q : Prop} [Decidable p] [Decidable q]
    (h : decide p=decide q) : p↔q := by
  by_cases hp : p <;> by_cases hq : q <;> simp_all

/-- The actual active letter slot depends only on its original
physical axis/sign and the two coarse comparison flags plus flip. -/
theorem sampledReserveSlot_eq_of_case_dot
    (r r' : ℝ) (i j i' j' : MaskIndex) (flip flip' : Bool)
    (hCase : sampledReserveCoarseCaseDot r i j flip=sampledReserveCoarseCaseDot r' i' j' flip')
    (l : SampledReserveLetterDot) :
    sampledReserveSlotDot r i j flip l=sampledReserveSlotDot r' i' j' flip' l := by
  have hfirst : decide (generalStreetAxisScaleDot false r j≤generalStreetAxisScaleDot false r i)=
      decide (generalStreetAxisScaleDot false r' j'≤generalStreetAxisScaleDot false r' i') :=
    congrArg (fun q : SampledReserveCoarseCaseDot=>q.1) hCase
  have hsecond : decide (generalStreetAxisScaleDot true r j≤generalStreetAxisScaleDot true r i)=
      decide (generalStreetAxisScaleDot true r' j'≤generalStreetAxisScaleDot true r' i') :=
    congrArg (fun q : SampledReserveCoarseCaseDot=>q.2.1) hCase
  have hflip : flip=flip' := congrArg (fun q : SampledReserveCoarseCaseDot=>q.2.2) hCase
  have hcmp (axis : Bool) :
      (generalStreetAxisScaleDot (!axis) r j≤generalStreetAxisScaleDot (!axis) r i)↔
      (generalStreetAxisScaleDot (!axis) r' j'≤generalStreetAxisScaleDot (!axis) r' i') := by
    cases axis
    · exact sampledReserveDecide_iff_dot hsecond
    · exact sampledReserveDecide_iff_dot hfirst
  by_cases h : generalStreetAxisScaleDot (!l.axis) r j≤generalStreetAxisScaleDot (!l.axis) r i
  · have h' := (hcmp l.axis).mp h
    simp [sampledReserveSlotDot,h,h',hflip]
  · have h' : ¬generalStreetAxisScaleDot (!l.axis) r' j'≤generalStreetAxisScaleDot (!l.axis) r' i' :=
      fun ht=>h ((hcmp l.axis).mpr ht)
    simp [sampledReserveSlotDot,h,h',hflip]

theorem sampledReserveLetterBlock_eq_of_case_dot
    (r r' : ℝ) (i j i' j' : MaskIndex) (flip flip' : Bool)
    (hCase : sampledReserveCoarseCaseDot r i j flip=sampledReserveCoarseCaseDot r' i' j' flip')
    (l : SampledReserveLetterDot) :
    sampledReserveLetterBlockDot r i j flip l=sampledReserveLetterBlockDot r' i' j' flip' l := by
  unfold sampledReserveLetterBlockDot
  rw [sampledReserveSlot_eq_of_case_dot r r' i j i' j' flip flip' hCase l]

theorem sampledAffineLetterBlockDirection_eq_of_case_dot {J : Type*} [DecidableEq J]
    (r r' : ℝ) (i j i' j' : MaskIndex) (flip flip' : Bool)
    (hCase : sampledReserveCoarseCaseDot r i j flip=sampledReserveCoarseCaseDot r' i' j' flip')
    (l : SampledAffineReserveLetterDot J) (k : J) :
    sampledAffineLetterBlockDirectionDot r i j flip l k=
      sampledAffineLetterBlockDirectionDot r' i' j' flip' l k := by
  unfold sampledAffineLetterBlockDirectionDot
  rw [sampledReserveSlot_eq_of_case_dot r r' i j i' j' flip flip' hCase
    (sampledAffineReserveLetter_eval_dot l 0)]

/-- Entire actual affine parameter map agrees pointwise,
including all original zero padding, in the same coarse case. -/
theorem sampledAffineReserveParams_eq_of_case_dot {J : Type*}
    (r r' : ℝ) (i j i' j' : MaskIndex) (flip flip' : Bool)
    (hCase : sampledReserveCoarseCaseDot r i j flip=sampledReserveCoarseCaseDot r' i' j' flip')
    (L : List (SampledAffineReserveLetterDot J)) (N : ℕ) (z : J→ℝ) :
    sampledAffineReserveParamsDot r i j flip L N z=
      sampledAffineReserveParamsDot r' i' j' flip' L N z := by
  funext a
  by_cases ha : a.val<L.length
  · simp only [sampledAffineReserveParamsDot,dite_eq_left ha]
    exact sampledReserveLetterBlock_eq_of_case_dot r r' i j i' j' flip flip' hCase
      (sampledAffineReserveLetter_eval_dot L[a.val] z)
  · simp [sampledAffineReserveParamsDot,ha]

theorem sampledAffineReserveDirection_eq_of_case_dot {J : Type*} [DecidableEq J]
    (r r' : ℝ) (i j i' j' : MaskIndex) (flip flip' : Bool)
    (hCase : sampledReserveCoarseCaseDot r i j flip=sampledReserveCoarseCaseDot r' i' j' flip')
    (L : List (SampledAffineReserveLetterDot J)) (N : ℕ) (k : J) :
    sampledAffineReserveDirectionDot r i j flip L N k=
      sampledAffineReserveDirectionDot r' i' j' flip' L N k := by
  funext a
  by_cases ha : a.val<L.length
  · simp only [sampledAffineReserveDirectionDot,dite_eq_left ha]
    exact sampledAffineLetterBlockDirection_eq_of_case_dot r r' i j i' j' flip flip' hCase L[a.val] k
  · simp [sampledAffineReserveDirectionDot,ha]

/-- Fixed literal sample mesh and physical order: equal case
gives the same actual original sample map, regardless of scale
magnitudes, independently for either physical coordinate order. -/
theorem sampledOrderedCommonReserveParams_eq_of_case_dot {d N : ℕ}
    (swapped : Bool) (h r r' : ℝ) (i j i' j' : MaskIndex) (flip flip' : Bool)
    (hCase : sampledReserveCoarseCaseDot r i j flip=sampledReserveCoarseCaseDot r' i' j' flip')
    (z : PureAxisColumnDot d N→ℝ) :
    sampledOrderedCommonReserveParamsDot swapped h r i j flip z=
      sampledOrderedCommonReserveParamsDot swapped h r' i' j' flip' z :=
  sampledAffineReserveParams_eq_of_case_dot r r' i j i' j' flip flip' hCase
    (sampledOrderedCommonLiteralLettersDot swapped h) (sampledCommonReserveCountDot h) z

theorem sampledOrderedCommonReserveBase_eq_of_case_dot {d N : ℕ}
    (swapped : Bool) (h r r' : ℝ) (i j i' j' : MaskIndex) (flip flip' : Bool)
    (hCase : sampledReserveCoarseCaseDot r i j flip=sampledReserveCoarseCaseDot r' i' j' flip') :
    sampledOrderedCommonReserveParamsDot (d:=d) (N:=N) swapped h r i j flip 0=
      sampledOrderedCommonReserveParamsDot (d:=d) (N:=N) swapped h r' i' j' flip' 0 :=
  sampledOrderedCommonReserveParams_eq_of_case_dot swapped h r r' i j i' j' flip flip' hCase 0

theorem sampledOrderedCommonReserveDirection_eq_of_case_dot {d N : ℕ}
    (swapped : Bool) (h r r' : ℝ) (i j i' j' : MaskIndex) (flip flip' : Bool)
    (hCase : sampledReserveCoarseCaseDot r i j flip=sampledReserveCoarseCaseDot r' i' j' flip')
    (k : PureAxisColumnDot d N) :
    sampledOrderedCommonReserveDirectionDot swapped h r i j flip k=
      sampledOrderedCommonReserveDirectionDot swapped h r' i' j' flip' k :=
  sampledAffineReserveDirection_eq_of_case_dot r r' i j i' j' flip flip' hCase
    (sampledOrderedCommonLiteralLettersDot swapped h) (sampledCommonReserveCountDot h) k

#print axioms sampledReserveSlot_eq_of_case_dot
#print axioms sampledReserveLetterBlock_eq_of_case_dot
#print axioms sampledAffineLetterBlockDirection_eq_of_case_dot
#print axioms sampledAffineReserveParams_eq_of_case_dot
#print axioms sampledAffineReserveDirection_eq_of_case_dot
#print axioms sampledOrderedCommonReserveParams_eq_of_case_dot
#print axioms sampledOrderedCommonReserveBase_eq_of_case_dot
#print axioms sampledOrderedCommonReserveDirection_eq_of_case_dot

end Wigner.SupplementPV
