module

public import WignerSupplementActualSampledPositiveReserveAffineDirectionsDot
public import WignerSupplementActualCanonicalAllReserveGramUniformDot

@[expose] public section
noncomputable section
namespace Wigner.SupplementPV
open WignerPaperISteinStreet Wigner.SupplementPV.AnalyticWordControlDot Flandrin.Graph
open scoped BigOperators

/-- The intrinsic sample axis true is X, false is the actual Y².
The physical axis equals that flag for the original product, and
is toggled for the transposed physical product. The original mask
indices are never swapped. -/
def sampledPhysicalOrderAxisDot (swapped axis : Bool) : Bool :=
  if swapped then !axis else axis

/-- Change only the physical axis of a literal sample letter.
Its actual sign, base and active affine coefficient are unchanged. -/
def sampledAffineReserveOrderDot {J : Type*} (swapped : Bool)
    (l : SampledAffineReserveLetterDot J) : SampledAffineReserveLetterDot J :=
  ⟨sampledPhysicalOrderAxisDot swapped l.axis,l.inverse,l.base,l.active⟩

def sampledOrderedCommonLiteralLettersDot {d N : ℕ} (swapped : Bool) (h : ℝ) :
    List (SampledAffineReserveLetterDot (PureAxisColumnDot d N)) :=
  (sampledCommonLiteralLettersDot h).map (sampledAffineReserveOrderDot swapped)

theorem sampled_ordered_common_literal_length_dot {d N : ℕ} (swapped : Bool) (h : ℝ) :
    (sampledOrderedCommonLiteralLettersDot (d:=d) (N:=N) swapped h).length =
      (sampledCommonLiteralLettersDot (d:=d) (N:=N) h).length := by
  simp [sampledOrderedCommonLiteralLettersDot]

def sampledOrderedCommonReserveParamsDot {d N : ℕ} (swapped : Bool)
    (h r : ℝ) (i j : MaskIndex) (flip : Bool) (z : PureAxisColumnDot d N→ℝ) :
    Fin (sampledCommonReserveCountDot (d:=d) (N:=N) h)→GeneralStreetBlockParamDot :=
  sampledAffineReserveParamsDot r i j flip (sampledOrderedCommonLiteralLettersDot swapped h)
    (sampledCommonReserveCountDot h) z

def sampledOrderedCommonReserveDirectionDot {d N : ℕ} (swapped : Bool)
    (h r : ℝ) (i j : MaskIndex) (flip : Bool) (k : PureAxisColumnDot d N) :
    Fin (sampledCommonReserveCountDot (d:=d) (N:=N) h)→GeneralStreetBlockParamDot :=
  sampledAffineReserveDirectionDot r i j flip (sampledOrderedCommonLiteralLettersDot swapped h)
    (sampledCommonReserveCountDot h) k

theorem sampled_ordered_common_reserve_axis_dot {d N : ℕ} (swapped : Bool)
    (h r : ℝ) (i j : MaskIndex) (flip : Bool) (k : PureAxisColumnDot d N) (t : ℝ) :
    sampledOrderedCommonReserveParamsDot swapped h r i j flip
      (t • (Pi.single k (1:ℝ) : PureAxisColumnDot d N→ℝ)) =
      sampledOrderedCommonReserveParamsDot swapped h r i j flip 0 +
        t•sampledOrderedCommonReserveDirectionDot swapped h r i j flip k :=
  sampled_affine_reserve_params_axis_dot r i j flip (sampledOrderedCommonLiteralLettersDot swapped h)
    (sampledCommonReserveCountDot h) k t

/-- The actual selected slot may change when the physical axis
changes: it is recomputed using the coarser of the same two actual
mask scales and the same inverse flag. The finite column list and
all active coefficients remain exactly the original ones. -/
theorem sampled_ordered_common_literal_base_slope_bound_dot {d N : ℕ}
    (swapped : Bool) (h : ℝ) (hh : 0≤h)
    (l : SampledAffineReserveLetterDot (PureAxisColumnDot d N))
    (hl : l∈sampledOrderedCommonLiteralLettersDot swapped h) :
    |l.base|≤h*((N+1 : ℕ):ℝ) ∧
      ∀ k : PureAxisColumnDot d N, |sampledAffineLetterSlopeDot l k|≤h*((N+1 : ℕ):ℝ) := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hl
  exact sampled_common_literal_base_slope_bound_dot h hh u hu

theorem sampled_ordered_common_reserve_direction_norm_dot {d N : ℕ}
    (swapped : Bool) (h r : ℝ) (i j : MaskIndex) (flip : Bool)
    (hh : 0≤h) (hOne : h*((N+1 : ℕ):ℝ)≤1) (k : PureAxisColumnDot d N) :
    ‖sampledOrderedCommonReserveDirectionDot swapped h r i j flip k‖≤1 := by
  apply sampled_affine_reserve_direction_norm_dot
  intro l hl
  exact ((sampled_ordered_common_literal_base_slope_bound_dot swapped h hh l hl).2 k).trans hOne

theorem sampled_ordered_common_reserve_base_norm_dot {d N : ℕ}
    (swapped : Bool) (h r : ℝ) (i j : MaskIndex) (flip : Bool) (hh : 0≤h) :
    ‖sampledOrderedCommonReserveParamsDot (d:=d) (N:=N) swapped h r i j flip 0‖≤h*((N+1 : ℕ):ℝ) := by
  apply sampled_affine_reserve_base_norm_dot _ _ _ _ _ _ (by positivity)
  intro l hl
  exact (sampled_ordered_common_literal_base_slope_bound_dot swapped h hh l hl).1

/-- Exact scalar coordinate of a literal ordered affine block.
The canonical scalar axes are the SAME fixed Bool-labelled physical
slots for both orders. The selected coefficient is the original
intrinsic affine slope, and every other scalar slot has coefficient
zero. The slot itself is selected using the true physical coarser
axis and sign; it is not assumed to be the original unswapped slot. -/
theorem sampled_ordered_affine_block_scalar_direction_dot {J : Type*} [DecidableEq J]
    (swapped : Bool) (r : ℝ) (i j : MaskIndex) (flip : Bool)
    (l : SampledAffineReserveLetterDot J) (k : J) (b : Fin 4) (axis : Bool) :
    let L := sampledAffineReserveOrderDot swapped l
    let slot := sampledReserveSlotDot r i j flip (sampledAffineReserveLetter_eval_dot L 0)
    (if axis then (sampledAffineLetterBlockDirectionDot r i j flip L k b).1
      else (sampledAffineLetterBlockDirectionDot r i j flip L k b).2) =
      if b=slot ∧ axis=L.axis then sampledAffineLetterSlopeDot l k else 0 := by
  dsimp only
  let L := sampledAffineReserveOrderDot swapped l
  let slot := sampledReserveSlotDot r i j flip (sampledAffineReserveLetter_eval_dot L 0)
  have hSlope : sampledAffineLetterSlopeDot L k = sampledAffineLetterSlopeDot l k := rfl
  change (if axis then ((Pi.single slot (sampledPhysicalAxisParamDot L.axis
    (sampledAffineLetterSlopeDot L k)) : GeneralStreetBlockParamDot) b).1
    else ((Pi.single slot (sampledPhysicalAxisParamDot L.axis
      (sampledAffineLetterSlopeDot L k)) : GeneralStreetBlockParamDot) b).2) =
      if b=slot ∧ axis=L.axis then sampledAffineLetterSlopeDot l k else 0
  rw [hSlope]
  by_cases hb : b=slot
  · subst b
    rw [Pi.single_eq_same]
    cases axis <;> cases ha : L.axis <;> simp [sampledPhysicalAxisParamDot]
  · rw [Pi.single_eq_of_ne hb]
    cases axis <;> simp [hb]

/-- The order-dependent sampled directions factor through ALL
the same fixed canonical physical scalar axes, with coefficients of
absolute value at most one. Only the sampled rows of coefficients
change with the true physical order, not the canonical enumeration. -/
theorem sampled_ordered_common_reserve_canonical_factorization_dot {d N m : ℕ}
    (swapped : Bool) (h r : ℝ) (i j : MaskIndex) (flip : Bool)
    (hh : 0≤h) (hOne : h*((N+1 : ℕ):ℝ)≤1)
    (T : (Fin (sampledCommonReserveCountDot (d:=d) (N:=N) h)→GeneralStreetBlockParamDot)→L[ℝ]
      (Fin m→ℝ)) :
    let n := sampledCommonReserveCountDot (d:=d) (N:=N) h
    let D := sampledOrderedCommonReserveDirectionDot (d:=d) (N:=N) swapped h r i j flip
    let M : Matrix (Fin m) (ReserveScalarIndexDot n) ℝ :=
      Matrix.of (fun a k => T (canonicalReserveDirectionDot n k) a)
    let C : Matrix (ReserveScalarIndexDot n) (PureAxisColumnDot d N) ℝ :=
      Matrix.of (fun k j => reserveScalarCoordinatesDot n (D j) k)
    let S : Matrix (Fin m) (PureAxisColumnDot d N) ℝ := Matrix.of (fun a j => T (D j) a)
    S=M*C ∧ ∀ k j, |C k j|≤1 := by
  exact canonical_reserve_matrix_factorization_dot T
    (sampledOrderedCommonReserveDirectionDot swapped h r i j flip)
    (fun k => sampled_ordered_common_reserve_direction_norm_dot swapped h r i j flip hh hOne k)

variable {G R : Type*} [Group G] [NormedRing R]

/-- The actual conjugated loop does not change its intrinsic pure
sample labels, product order or sample times. Each physical
letter, however, uses the order-dependent actual mask axis. -/
theorem sampled_ordered_literal_column_representation_dot {d N : ℕ}
    (swapped : Bool) (g : ℝ×ℝ→G) (r : ℝ) (i j : MaskIndex) (h : ℝ)
    (φ : GeneralStreetSpaceDot G→R) (hOne : φ generalStreetGroupOneDot=1)
    (hMul : ∀ a b, φ (generalStreetGroupMulDot a b)=φ a*φ b)
    (Z : Bool→ℝ→R)
    (hAtom : ∀ axis t, φ (sampledCoarseAugmentedAtomDot g r i j
      (sampledPhysicalOrderAxisDot swapped axis) t)=Z axis t)
    (U : PureAxisSampleDot N→Rˣ)
    (hU : ∀ k, (U k:R)=Z k.1 (sampledPureAxisTimeDot h k))
    (col : PureAxisColumnDot d N) (z : PureAxisColumnDot d N→ℝ) :
    φ (sampledStreetListValueDot ((sampledColumnLiteralLettersDot h col).map
      (fun l => sampledReserveLetterValueDot g r i j
        (sampledAffineReserveLetter_eval_dot (sampledAffineReserveOrderDot swapped l) z)))) =
      sampledColumnLoopDot U U (fun k => Z k.1) (sampledPureAxisTimeDot h) col (z col) := by
  let ev := fun l : SampledAffineReserveLetterDot (PureAxisColumnDot d N) =>
    φ (sampledReserveLetterValueDot g r i j
      (sampledAffineReserveLetter_eval_dot (sampledAffineReserveOrderDot swapped l) z))
  have hPos (k : PureAxisSampleDot N) :
      ev (sampledFixedLetterDot h false k)=(U k:R) := by
    simp [ev,sampledFixedLetterDot,sampledAffineReserveOrderDot,sampledAffineReserveLetter_eval_dot,
      sampledReserveLetterValueDot,hAtom,hU]
  have hNeg (k : PureAxisSampleDot N) :
      ev (sampledFixedLetterDot h true k)=(↑((U k)⁻¹):R) := by
    change φ (generalStreetGroupInvDot (sampledCoarseAugmentedAtomDot g r i j
      (sampledPhysicalOrderAxisDot swapped k.1) (sampledPureAxisTimeDot h k+0)))=_
    rw [add_zero]
    exact sampled_street_representation_inverse_unit_dot φ hOne hMul _ (U k)
      ((hAtom _ _).trans (hU k).symm)
  have hActive :
      ev (sampledActiveLetterDot h col)=Z col.2.1
        (sampledPureAxisTimeDot h col.2+sampledPureAxisTimeDot h col.2*z col) := by
    simp [ev,sampledActiveLetterDot,sampledAffineReserveOrderDot,sampledAffineReserveLetter_eval_dot,
      sampledReserveLetterValueDot,hAtom]
  rw [sampled_street_list_representation_dot φ hOne hMul,List.map_map]
  change ((sampledColumnLiteralLettersDot h col).map ev).prod = _
  let w := List.ofFn col.1.2
  change (((w.map (sampledFixedLetterDot h true)) ++
    [sampledFixedLetterDot h true col.2,sampledActiveLetterDot h col] ++
    (w.reverse.map (sampledFixedLetterDot h false))).map ev).prod = _
  simp only [List.map_append,List.prod_append,List.map_map,Function.comp_def,
    List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,hNeg,hPos,hActive,
    sampled_inverse_prefix_value_dot,sampled_inverse_prefix_reverse_value_dot]
  simp only [sampledColumnLoopDot,conjugatedLeftBodyLoopDot,w,mul_assoc]

/-- Exact ordered positive-word representation for either physical
coordinate order. The same common literal list of intrinsic sampled
columns is used. Only that list's physical axis labels are changed,
and the same power-minus-one count pads it by actual identities. -/
theorem sampled_ordered_common_positive_reserve_representation_dot {d N : ℕ}
    (swapped : Bool) (g : ℝ×ℝ→G) (hg : g 0=1)
    (r : ℝ) (i j : MaskIndex) (flip : Bool) (h : ℝ)
    (φ : GeneralStreetSpaceDot G→R) (hOne : φ generalStreetGroupOneDot=1)
    (hMul : ∀ a b, φ (generalStreetGroupMulDot a b)=φ a*φ b)
    (Z : Bool→ℝ→R)
    (hAtom : ∀ axis t, φ (sampledCoarseAugmentedAtomDot g r i j
      (sampledPhysicalOrderAxisDot swapped axis) t)=Z axis t)
    (U : PureAxisSampleDot N→Rˣ)
    (hU : ∀ k, (U k:R)=Z k.1 (sampledPureAxisTimeDot h k))
    (z : PureAxisColumnDot d N→ℝ) :
    φ (generalStreetInnerWordDot g r i j flip (sampledCommonReserveCountDot (d:=d) (N:=N) h)
      (sampledOrderedCommonReserveParamsDot swapped h r i j flip z)) =
      sampledCommonIdentityLoopWordDot (d:=d) U U (fun k => Z k.1) (sampledPureAxisTimeDot h) z := by
  have hLen : (sampledOrderedCommonLiteralLettersDot (d:=d) (N:=N) swapped h).length≤
      sampledCommonReserveCountDot (d:=d) (N:=N) h := by
    rw [sampled_ordered_common_literal_length_dot]
    exact sampled_reserve_pow2_minus_one_large_dot _
  rw [sampledOrderedCommonReserveParamsDot,
    sampled_affine_reserve_params_eq_padded_dot r i j flip _ _ hLen z,
    sampled_reserve_literal_word_embedding_dot g hg]
  let w := (Finset.univ : Finset (PureAxisColumnDot d N)).toList
  simp only [sampledOrderedCommonLiteralLettersDot,sampledCommonLiteralLettersDot,
    List.map_map,Function.comp_def]
  change φ (sampledStreetListValueDot ((w.flatMap (sampledColumnLiteralLettersDot h)).map
    (fun l => sampledReserveLetterValueDot g r i j
      (sampledAffineReserveLetter_eval_dot (sampledAffineReserveOrderDot swapped l) z)))) =
      orderedIdentityLoopProductDot w (sampledColumnLoopDot U U (fun k => Z k.1) (sampledPureAxisTimeDot h)) z
  induction w with
  | nil => exact hOne
  | cons col w ih =>
    simp only [List.flatMap_cons,List.map_append,sampled_street_list_append_dot,hMul]
    rw [sampled_ordered_literal_column_representation_dot swapped g r i j h φ hOne hMul Z hAtom U hU col z,ih]
    rfl

variable [NormedAlgebra ℝ R]

/-- Actual full word derivative in the ordered padded parameters:
the directional coefficients are the unchanged affine derivatives
of the literal active letters, including the precise physical slot
chosen by its axis and sign. -/
theorem sampled_ordered_common_reserve_actual_derivative_dot {d N : ℕ}
    (swapped : Bool) (h r : ℝ) (i j : MaskIndex) (flip : Bool)
    (F : (Fin (sampledCommonReserveCountDot (d:=d) (N:=N) h)→GeneralStreetBlockParamDot)→R)
    (W : (PureAxisColumnDot d N→ℝ)→R)
    (hEq : ∀ z, F (sampledOrderedCommonReserveParamsDot swapped h r i j flip z)=W z)
    (hDiffF : DifferentiableAt ℝ F (sampledOrderedCommonReserveParamsDot swapped h r i j flip 0))
    (hDiffW : DifferentiableAt ℝ W 0) (hW₀ : W 0=1) :
    F (sampledOrderedCommonReserveParamsDot swapped h r i j flip 0)=1 ∧
      ∀ k : PureAxisColumnDot d N,
        fderiv ℝ F (sampledOrderedCommonReserveParamsDot swapped h r i j flip 0)
          (sampledOrderedCommonReserveDirectionDot swapped h r i j flip k) =
        fderiv ℝ W 0 (Pi.single k (1:ℝ) : PureAxisColumnDot d N→ℝ) := by
  refine ⟨(hEq 0).trans hW₀,?_⟩
  intro k
  let b := sampledOrderedCommonReserveParamsDot (d:=d) (N:=N) swapped h r i j flip 0
  let v := sampledOrderedCommonReserveDirectionDot swapped h r i j flip k
  let e : PureAxisColumnDot d N→ℝ := Pi.single k (1:ℝ)
  have hLine : HasDerivAt (fun t : ℝ => b+t•v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add b
  have hFLine : HasDerivAt (fun t : ℝ => F (b+t•v)) (fderiv ℝ F b v) 0 := by
    exact hDiffF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLine (by simp [b])
  have hELine : HasDerivAt (fun t : ℝ => t•e) e 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const e
  have hWLine : HasDerivAt (fun t : ℝ => W (t•e)) (fderiv ℝ W 0 e) 0 :=
    hDiffW.hasFDerivAt.comp_hasDerivAt_of_eq 0 hELine (by simp)
  have hLineEq : (fun t : ℝ => F (b+t•v)) = fun t => W (t•e) := by
    funext t
    change F (sampledOrderedCommonReserveParamsDot swapped h r i j flip 0+
      t•sampledOrderedCommonReserveDirectionDot swapped h r i j flip k)=
        W (t • (Pi.single k (1:ℝ) : PureAxisColumnDot d N→ℝ))
    rw [←sampled_ordered_common_reserve_axis_dot swapped h r i j flip k t,hEq]
  rw [hLineEq] at hFLine
  exact hFLine.deriv.symm.trans hWLine.deriv

#print axioms sampled_ordered_common_literal_length_dot
#print axioms sampled_ordered_common_reserve_axis_dot
#print axioms sampled_ordered_common_literal_base_slope_bound_dot
#print axioms sampled_ordered_common_reserve_direction_norm_dot
#print axioms sampled_ordered_common_reserve_base_norm_dot
#print axioms sampled_ordered_affine_block_scalar_direction_dot
#print axioms sampled_ordered_common_reserve_canonical_factorization_dot
#print axioms sampled_ordered_literal_column_representation_dot
#print axioms sampled_ordered_common_positive_reserve_representation_dot
#print axioms sampled_ordered_common_reserve_actual_derivative_dot

end Wigner.SupplementPV
