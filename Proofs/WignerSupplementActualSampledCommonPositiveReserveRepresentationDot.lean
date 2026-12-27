module

public import WignerPaperISteinStreetActualMatrixSampledIdentityLoopDot
public import WignerSupplementActualSampledPositiveReserveLiteralWordDot

@[expose] public section
noncomputable section
open Set
open scoped BigOperators

namespace Wigner.SupplementPV
open WignerPaperISteinStreet Wigner.SupplementPV.AnalyticWordControlDot Flandrin.Graph

/-- A fixed literal reserve letter has either a constant parameter
or one prescribed affine coordinate. Its axis and sign never change
with the free loop parameters. -/
structure SampledAffineReserveLetterDot (J : Type*) where
  axis : Bool
  inverse : Bool
  base : ℝ
  active : Option (J×ℝ)

def sampledAffineReserveLetter_eval_dot {J : Type*} (l : SampledAffineReserveLetterDot J)
    (z : J → ℝ) : SampledReserveLetterDot :=
  ⟨l.axis,l.inverse,l.base+(match l.active with | none => 0 | some a => a.2*z a.1)⟩

abbrev PureAxisSampleDot (N : ℕ) := AxisSampleIndexDot Bool N
abbrev PureAxisColumnDot (d N : ℕ) :=
  SampledOrbitColumnIndexDot d (PureAxisSampleDot N) (PureAxisSampleDot N)

def sampledPureAxisTimeDot {N : ℕ} (h : ℝ) (k : PureAxisSampleDot N) : ℝ :=
  h*(k.2.val:ℝ)

def sampledFixedLetterDot {J : Type*} {N : ℕ} (h : ℝ) (inverse : Bool)
    (k : PureAxisSampleDot N) : SampledAffineReserveLetterDot J :=
  ⟨k.1,inverse,sampledPureAxisTimeDot h k,none⟩

def sampledActiveLetterDot {d N : ℕ} (h : ℝ) (j : PureAxisColumnDot d N) :
    SampledAffineReserveLetterDot (PureAxisColumnDot d N) :=
  ⟨j.2.1,false,sampledPureAxisTimeDot h j.2,some (j,sampledPureAxisTimeDot h j.2)⟩

/-- The literal signed letter list of P U⁻¹ Z(s+s u) P⁻¹.
The prefix lists are the same inverse sample list and its reversed
positive list. Exactly one letter is an active affine parameter. -/
def sampledColumnLiteralLettersDot {d N : ℕ} (h : ℝ) (j : PureAxisColumnDot d N) :
    List (SampledAffineReserveLetterDot (PureAxisColumnDot d N)) :=
  let w := List.ofFn j.1.2
  w.map (sampledFixedLetterDot h true) ++
    [sampledFixedLetterDot h true j.2,sampledActiveLetterDot h j] ++
    w.reverse.map (sampledFixedLetterDot h false)

def sampledCommonLiteralLettersDot {d N : ℕ} (h : ℝ) :
    List (SampledAffineReserveLetterDot (PureAxisColumnDot d N)) :=
  (Finset.univ : Finset (PureAxisColumnDot d N)).toList.flatMap
    (sampledColumnLiteralLettersDot h)

def sampledCommonEvaluatedLettersDot {d N : ℕ} (h : ℝ) (z : PureAxisColumnDot d N → ℝ) :
    List SampledReserveLetterDot :=
  (sampledCommonLiteralLettersDot h).map (fun l => sampledAffineReserveLetter_eval_dot l z)

/-- The count of actual positive blocks is fixed before the true frame
and every free loop coordinate. It has the required power-minus-one
form and accommodates every literal letter, padded only by identities. -/
def sampledCommonReserveCountDot {d N : ℕ} (h : ℝ) : ℕ :=
  2^((sampledCommonLiteralLettersDot (d:=d) (N:=N) h).length+1)-1

def sampledCommonReserveParamsDot {d N : ℕ} (h r : ℝ) (i j : MaskIndex) (flip : Bool)
    (z : PureAxisColumnDot d N→ℝ) :
    Fin (sampledCommonReserveCountDot (d:=d) (N:=N) h)→GeneralStreetBlockParamDot :=
  sampledReservePaddedParamsDot r i j flip (sampledCommonEvaluatedLettersDot h z)
    (sampledCommonReserveCountDot (d:=d) (N:=N) h) (by
      rw [sampledCommonEvaluatedLettersDot,List.length_map]
      exact sampled_reserve_pow2_minus_one_large_dot _)

variable {G R : Type*} [Group G] [NormedRing R]

/-- An actual multiplicative matrix representation of the augmented
group sends its literal ordered product to the ordered matrix product. -/
theorem sampled_street_list_representation_dot
    (φ : GeneralStreetSpaceDot G→R)
    (hOne : φ generalStreetGroupOneDot=1)
    (hMul : ∀ a b, φ (generalStreetGroupMulDot a b)=φ a*φ b)
    (L : List (GeneralStreetSpaceDot G)) :
    φ (sampledStreetListValueDot L) = (L.map φ).prod := by
  induction L with
  | nil => exact hOne
  | cons a L ih =>
    change φ (generalStreetGroupMulDot a (sampledStreetListValueDot L)) = φ a*(L.map φ).prod
    rw [hMul,ih]

theorem sampled_street_representation_inverse_unit_dot
    (φ : GeneralStreetSpaceDot G→R)
    (hOne : φ generalStreetGroupOneDot=1)
    (hMul : ∀ a b, φ (generalStreetGroupMulDot a b)=φ a*φ b)
    (a : GeneralStreetSpaceDot G) (u : Rˣ) (hu : φ a=(↑u:R)) :
    φ (generalStreetGroupInvDot a) = (↑(u⁻¹):R) := by
  calc
    _ = φ (generalStreetGroupInvDot a)*1 := (mul_one _).symm
    _ = φ (generalStreetGroupInvDot a)*((↑u:R)*(↑(u⁻¹):R)) := by
      rw [Units.mul_inv]
    _ = (φ (generalStreetGroupInvDot a)*φ a)*(↑(u⁻¹):R) := by
      rw [hu,mul_assoc]
    _ = _ := by rw [←hMul,generalStreetGroup_invMul_dot,hOne,one_mul]

theorem sampled_inverse_prefix_value_dot {S : Type*}
    (U : S→Rˣ) (w : List S) :
    (w.map fun k => (↑((U k)⁻¹):R)).prod = (↑(sampledInversePrefixDot U w):R) := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    change (↑((U s)⁻¹):R)*(w.map fun k => (↑((U k)⁻¹):R)).prod =
      (↑((U s)⁻¹*sampledInversePrefixDot U w):R)
    rw [ih,Units.val_mul]

theorem sampled_inverse_prefix_reverse_value_dot {S : Type*}
    (U : S→Rˣ) (w : List S) :
    (w.reverse.map fun k => (↑(U k):R)).prod = (↑((sampledInversePrefixDot U w)⁻¹):R) := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    rw [List.reverse_cons,List.map_append,List.prod_append,ih]
    change (↑((sampledInversePrefixDot U w)⁻¹):R) * ((↑(U s):R)*1) =
      (↑(((U s)⁻¹*sampledInversePrefixDot U w)⁻¹):R)
    rw [mul_one,mul_inv_rev,inv_inv,Units.val_mul]

/-- Each literal signed list maps to precisely the actual sample
identity loop, using actual sample units and the actual coarser-axis
curve values. Inverse letters come from group inversion and the
multiplicative representation; no reflected argument is used. -/
theorem sampled_literal_column_representation_dot {d N : ℕ}
    (g : ℝ×ℝ→G) (r : ℝ) (i j : MaskIndex) (h : ℝ)
    (φ : GeneralStreetSpaceDot G→R) (hOne : φ generalStreetGroupOneDot=1)
    (hMul : ∀ a b, φ (generalStreetGroupMulDot a b)=φ a*φ b)
    (Z : Bool→ℝ→R)
    (hAtom : ∀ axis t, φ (sampledCoarseAugmentedAtomDot g r i j axis t)=Z axis t)
    (U : PureAxisSampleDot N→Rˣ)
    (hU : ∀ k, (U k:R)=Z k.1 (sampledPureAxisTimeDot h k))
    (col : PureAxisColumnDot d N) (z : PureAxisColumnDot d N→ℝ) :
    φ (sampledStreetListValueDot ((sampledColumnLiteralLettersDot h col).map
      (fun l => sampledReserveLetterValueDot g r i j (sampledAffineReserveLetter_eval_dot l z)))) =
      sampledColumnLoopDot U U (fun k => Z k.1) (sampledPureAxisTimeDot h) col (z col) := by
  let ev := fun l : SampledAffineReserveLetterDot (PureAxisColumnDot d N) =>
    φ (sampledReserveLetterValueDot g r i j (sampledAffineReserveLetter_eval_dot l z))
  have hPos (k : PureAxisSampleDot N) :
      ev (sampledFixedLetterDot h false k)=(U k:R) := by
    simp [ev,sampledFixedLetterDot,sampledAffineReserveLetter_eval_dot,sampledReserveLetterValueDot,hAtom,hU]
  have hNeg (k : PureAxisSampleDot N) :
      ev (sampledFixedLetterDot h true k)=(↑((U k)⁻¹):R) := by
    change φ (generalStreetGroupInvDot (sampledCoarseAugmentedAtomDot g r i j k.1
      (sampledPureAxisTimeDot h k+0)))=_
    rw [add_zero]
    exact sampled_street_representation_inverse_unit_dot φ hOne hMul _ (U k)
      ((hAtom _ _).trans (hU k).symm)
  have hActive :
      ev (sampledActiveLetterDot h col)=Z col.2.1
        (sampledPureAxisTimeDot h col.2+sampledPureAxisTimeDot h col.2*z col) := by
    simp [ev,sampledActiveLetterDot,sampledAffineReserveLetter_eval_dot,sampledReserveLetterValueDot,hAtom]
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

/-- Actual common positive reserve word equality, with the original
coarser-axis sample unit word embedded literally in the exact blocks.
The number of blocks has the required positive-power form; all other
parameters are fixed zero identities. -/
theorem sampled_common_positive_reserve_representation_dot {d N : ℕ}
    (g : ℝ×ℝ→G) (hg : g 0=1) (r : ℝ) (i j : MaskIndex) (flip : Bool) (h : ℝ)
    (φ : GeneralStreetSpaceDot G→R) (hOne : φ generalStreetGroupOneDot=1)
    (hMul : ∀ a b, φ (generalStreetGroupMulDot a b)=φ a*φ b)
    (Z : Bool→ℝ→R)
    (hAtom : ∀ axis t, φ (sampledCoarseAugmentedAtomDot g r i j axis t)=Z axis t)
    (U : PureAxisSampleDot N→Rˣ)
    (hU : ∀ k, (U k:R)=Z k.1 (sampledPureAxisTimeDot h k))
    (z : PureAxisColumnDot d N→ℝ) :
    φ (generalStreetInnerWordDot g r i j flip (sampledCommonReserveCountDot (d:=d) (N:=N) h)
      (sampledCommonReserveParamsDot h r i j flip z)) =
      sampledCommonIdentityLoopWordDot (d:=d) U U (fun k => Z k.1) (sampledPureAxisTimeDot h) z := by
  rw [sampledCommonReserveParamsDot,sampled_reserve_literal_word_embedding_dot g hg]
  let w := (Finset.univ : Finset (PureAxisColumnDot d N)).toList
  change φ (sampledStreetListValueDot (((w.flatMap (sampledColumnLiteralLettersDot h)).map
    (fun l => sampledAffineReserveLetter_eval_dot l z)).map (sampledReserveLetterValueDot g r i j))) =
      orderedIdentityLoopProductDot w (sampledColumnLoopDot U U (fun k => Z k.1) (sampledPureAxisTimeDot h)) z
  induction w with
  | nil => exact hOne
  | cons col w ih =>
    simp only [List.flatMap_cons,List.map_append,sampled_street_list_append_dot,hMul]
    change φ (sampledStreetListValueDot (((sampledColumnLiteralLettersDot h col).map
      (fun l => sampledAffineReserveLetter_eval_dot l z)).map (sampledReserveLetterValueDot g r i j))) *
      φ (sampledStreetListValueDot (((w.flatMap (sampledColumnLiteralLettersDot h)).map
        (fun l => sampledAffineReserveLetter_eval_dot l z)).map (sampledReserveLetterValueDot g r i j))) =
      sampledColumnLoopDot U U (fun k => Z k.1) (sampledPureAxisTimeDot h) col (z col) *
        orderedIdentityLoopProductDot w (sampledColumnLoopDot U U (fun k => Z k.1) (sampledPureAxisTimeDot h)) z
    rw [ih, List.map_map, Function.comp_def,
      sampled_literal_column_representation_dot g r i j h φ hOne hMul Z hAtom U hU col z]

#print axioms sampled_street_list_representation_dot
#print axioms sampled_street_representation_inverse_unit_dot
#print axioms sampled_inverse_prefix_value_dot
#print axioms sampled_inverse_prefix_reverse_value_dot
#print axioms sampled_literal_column_representation_dot
#print axioms sampled_common_positive_reserve_representation_dot

end Wigner.SupplementPV
