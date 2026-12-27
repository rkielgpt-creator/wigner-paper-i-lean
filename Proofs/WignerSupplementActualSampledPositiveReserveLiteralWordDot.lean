module

public import WignerSupplementGeneralStreetPositiveReservedMomentDot
public import WignerSupplementGeneralStreetReservedDifferenceInputDot
public import Mathlib.Tactic.FinCases
public import Lean.Elab.Tactic.Omega

@[expose] public section
noncomputable section
namespace Wigner.SupplementPV
open WignerPaperISteinStreet Flandrin.Graph Set
open scoped BigOperators

/-- Axis=true is the actual X axis (first physical coordinate);
axis=false is the actual Y² axis (second physical coordinate).
The existing street axis-scale flag uses the opposite convention. -/
def sampledPhysicalAxisParamDot (axis : Bool) (t : ℝ) : ℝ×ℝ :=
  if axis then (t,0) else (0,t)

def sampledCoarseAxisScaleDot (axis : Bool) (r : ℝ) (i j : MaskIndex) : ℝ :=
  max (generalStreetAxisScaleDot (!axis) r i) (generalStreetAxisScaleDot (!axis) r j)

structure SampledReserveLetterDot where
  axis : Bool
  inverse : Bool
  arg : ℝ

/-- The coarser actual axis can come from i or j. In either case,
the literal positive four-factor block contains each required sign.
No unconstrained signed atom is inserted into the positive word. -/
def sampledReserveSlotDot (r : ℝ) (i j : MaskIndex) (flip : Bool)
    (l : SampledReserveLetterDot) : Fin 4 :=
  if generalStreetAxisScaleDot (!l.axis) r j ≤ generalStreetAxisScaleDot (!l.axis) r i then
    if l.inverse = !flip then 0 else 3
  else if l.inverse = flip then 1 else 2

def sampledReserveLetterBlockDot (r : ℝ) (i j : MaskIndex) (flip : Bool)
    (l : SampledReserveLetterDot) : GeneralStreetBlockParamDot :=
  Pi.single (sampledReserveSlotDot r i j flip l) (sampledPhysicalAxisParamDot l.axis l.arg)

def sampledCoarseAugmentedAtomDot {G : Type*} [Group G] (g : ℝ×ℝ→G)
    (r : ℝ) (i j : MaskIndex) (axis : Bool) (t : ℝ) : GeneralStreetSpaceDot G :=
  (g (sampledPhysicalAxisParamDot axis (sampledCoarseAxisScaleDot axis r i j*t)),
    sampledPhysicalAxisParamDot axis (sampledCoarseAxisScaleDot axis r i j*t))

def sampledReserveLetterValueDot {G : Type*} [Group G] (g : ℝ×ℝ→G)
    (r : ℝ) (i j : MaskIndex) (l : SampledReserveLetterDot) : GeneralStreetSpaceDot G :=
  if l.inverse then generalStreetGroupInvDot (sampledCoarseAugmentedAtomDot g r i j l.axis l.arg)
  else sampledCoarseAugmentedAtomDot g r i j l.axis l.arg

theorem sampled_maskArgs_coarse_first_dot (axis : Bool) (r : ℝ) (i j : MaskIndex) (t : ℝ)
    (h : generalStreetAxisScaleDot (!axis) r j ≤ generalStreetAxisScaleDot (!axis) r i) :
    maskArgs r i (sampledPhysicalAxisParamDot axis t) =
      sampledPhysicalAxisParamDot axis (sampledCoarseAxisScaleDot axis r i j*t) := by
  rw [sampledCoarseAxisScaleDot,max_eq_left h]
  cases axis <;> simp [sampledPhysicalAxisParamDot,generalStreetAxisScaleDot,maskArgs]

theorem sampled_maskArgs_coarse_second_dot (axis : Bool) (r : ℝ) (i j : MaskIndex) (t : ℝ)
    (h : generalStreetAxisScaleDot (!axis) r i ≤ generalStreetAxisScaleDot (!axis) r j) :
    maskArgs r j (sampledPhysicalAxisParamDot axis t) =
      sampledPhysicalAxisParamDot axis (sampledCoarseAxisScaleDot axis r i j*t) := by
  rw [sampledCoarseAxisScaleDot,max_eq_right h]
  cases axis <;> simp [sampledPhysicalAxisParamDot,generalStreetAxisScaleDot,maskArgs]

theorem generalStreet_signed_group_zero_sampled_dot {G : Type*} [Group G]
    (g : ℝ×ℝ→G) (hg : g 0=1) (r : ℝ) (inverse : Bool) (i : MaskIndex) :
    generalStreetSignedGroupDot g r inverse i 0 = generalStreetGroupOneDot := by
  change g (0, 0) = 1 at hg
  cases inverse <;>
    simp [generalStreetSignedGroupDot,generalStreetAtomGroupDot,maskArgs,hg,
      generalStreetGroupOneDot,generalStreetGroupInvDot]

/-- Set three of the actual four block parameters to zero. The
remaining block is exactly the chosen literal signed factor, not a
different block or a parameter reflection. -/
theorem generalStreet_block_single_slot_sampled_dot {G : Type*} [Group G]
    (g : ℝ×ℝ→G) (hg : g 0=1) (r : ℝ) (i j : MaskIndex) (flip : Bool)
    (k : Fin 4) (z : ℝ×ℝ) :
    generalStreetBlockWordDot g r i j flip (Pi.single k z : GeneralStreetBlockParamDot) =
      generalStreetBlockGroupFamilyDot g r i j flip k z := by
  have hfour (a : Fin 4 → GeneralStreetSpaceDot G) :
      generalStreetOrderedGroupDot 4 a =
        generalStreetGroupMulDot (a 0) (generalStreetGroupMulDot (a 1)
          (generalStreetGroupMulDot (a 2) (generalStreetGroupMulDot (a 3) generalStreetGroupOneDot))) := rfl
  rw [generalStreetBlockWordDot,hfour]
  fin_cases k <;>
    simp [generalStreetBlockGroupFamilyDot,
      generalStreet_signed_group_zero_sampled_dot g hg,
      generalStreetGroup_mulOne_dot,generalStreetGroup_oneMul_dot]

theorem generalStreet_block_zero_sampled_dot {G : Type*} [Group G]
    (g : ℝ×ℝ→G) (hg : g 0=1) (r : ℝ) (i j : MaskIndex) (flip : Bool) :
    generalStreetBlockWordDot g r i j flip 0 = generalStreetGroupOneDot := by
  have h := generalStreet_block_single_slot_sampled_dot g hg r i j flip (0:Fin 4) 0
  simpa [generalStreetBlockGroupFamilyDot,generalStreet_signed_group_zero_sampled_dot g hg] using h

/-- Each literal signed coarser-axis atom is one actual positive
block with exactly one active letter. Both the group coordinate and
central additive coordinate use the exact maskArgs. -/
theorem sampled_reserve_letter_block_eq_dot {G : Type*} [Group G]
    (g : ℝ×ℝ→G) (hg : g 0=1) (r : ℝ) (i j : MaskIndex) (flip : Bool)
    (l : SampledReserveLetterDot) :
    generalStreetBlockWordDot g r i j flip (sampledReserveLetterBlockDot r i j flip l) =
      sampledReserveLetterValueDot g r i j l := by
  rw [sampledReserveLetterBlockDot,generalStreet_block_single_slot_sampled_dot g hg]
  rcases l with ⟨axis,inverse,t⟩
  by_cases h : generalStreetAxisScaleDot (!axis) r j ≤ generalStreetAxisScaleDot (!axis) r i
  · have hm := sampled_maskArgs_coarse_first_dot axis r i j t h
    cases flip <;> cases inverse <;>
      simp [sampledReserveSlotDot,h,generalStreetBlockGroupFamilyDot,generalStreetSignedGroupDot,
        generalStreetAtomGroupDot,sampledReserveLetterValueDot,sampledCoarseAugmentedAtomDot,hm]
  · have hm := sampled_maskArgs_coarse_second_dot axis r i j t (le_of_not_ge h)
    cases flip <;> cases inverse <;>
      simp [sampledReserveSlotDot,h,generalStreetBlockGroupFamilyDot,generalStreetSignedGroupDot,
        generalStreetAtomGroupDot,sampledReserveLetterValueDot,sampledCoarseAugmentedAtomDot,hm]

def sampledStreetListValueDot {G : Type*} [Group G] (L : List (GeneralStreetSpaceDot G)) :
    GeneralStreetSpaceDot G :=
  L.foldr generalStreetGroupMulDot generalStreetGroupOneDot

theorem sampled_street_ordered_list_eq_dot {G : Type*} [Group G] (n : ℕ)
    (a : Fin n → GeneralStreetSpaceDot G) :
    generalStreetOrderedGroupDot n a = sampledStreetListValueDot (List.ofFn a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change generalStreetGroupMulDot (a 0) (generalStreetOrderedGroupDot n (fun k => a k.succ)) =
      (List.ofFn a).foldr generalStreetGroupMulDot generalStreetGroupOneDot
    rw [List.ofFn_succ,List.foldr_cons,ih]
    rfl

theorem sampled_street_list_append_dot {G : Type*} [Group G]
    (L M : List (GeneralStreetSpaceDot G)) :
    sampledStreetListValueDot (L++M) =
      generalStreetGroupMulDot (sampledStreetListValueDot L) (sampledStreetListValueDot M) := by
  induction L with
  | nil => simp [sampledStreetListValueDot,generalStreetGroup_oneMul_dot]
  | cons a L ih =>
    change generalStreetGroupMulDot a (sampledStreetListValueDot (L++M)) =
      generalStreetGroupMulDot (generalStreetGroupMulDot a (sampledStreetListValueDot L))
        (sampledStreetListValueDot M)
    rw [ih,generalStreetGroup_assoc_dot]

theorem sampled_street_list_replicate_one_dot {G : Type*} [Group G] (n : ℕ) :
    sampledStreetListValueDot (List.replicate n (generalStreetGroupOneDot : GeneralStreetSpaceDot G)) =
      generalStreetGroupOneDot := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change generalStreetGroupMulDot generalStreetGroupOneDot
      (sampledStreetListValueDot (List.replicate n generalStreetGroupOneDot)) = generalStreetGroupOneDot
    rw [ih,generalStreetGroup_oneMul_dot]

def sampledReservePaddedBlockListDot (r : ℝ) (i j : MaskIndex) (flip : Bool)
    (L : List SampledReserveLetterDot) (n : ℕ) : List GeneralStreetBlockParamDot :=
  L.map (sampledReserveLetterBlockDot r i j flip) ++ List.replicate (n-L.length) 0

theorem sampled_reserve_padded_length_dot (r : ℝ) (i j : MaskIndex) (flip : Bool)
    (L : List SampledReserveLetterDot) (n : ℕ) (hn : L.length≤n) :
    (sampledReservePaddedBlockListDot r i j flip L n).length=n := by
  simp [sampledReservePaddedBlockListDot,Nat.add_sub_of_le hn]

def sampledReservePaddedParamsDot (r : ℝ) (i j : MaskIndex) (flip : Bool)
    (L : List SampledReserveLetterDot) (n : ℕ) (hn : L.length≤n) :
    Fin n → GeneralStreetBlockParamDot :=
  fun k => (sampledReservePaddedBlockListDot r i j flip L n)[k.val]'(by
    rw [sampled_reserve_padded_length_dot r i j flip L n hn]
    exact k.isLt)

theorem sampled_reserve_padded_ofFn_dot (r : ℝ) (i j : MaskIndex) (flip : Bool)
    (L : List SampledReserveLetterDot) (n : ℕ) (hn : L.length≤n) :
    List.ofFn (sampledReservePaddedParamsDot r i j flip L n hn) =
      sampledReservePaddedBlockListDot r i j flip L n := by
  apply List.ext_getElem
  · rw [List.length_ofFn,sampled_reserve_padded_length_dot r i j flip L n hn]
  · intro k hk₁ hk₂
    simp only [List.getElem_ofFn,sampledReservePaddedParamsDot]

/-- Every finite literal signed original-axis word embeds into the
ACTUAL positive reserved inner word, one active letter per block and
all padding blocks at zero. Chronological order and central coordinates
are preserved. The caller can choose an allowed power-of-two-minus-one
number of blocks larger than the literal length. -/
theorem sampled_reserve_literal_word_embedding_dot {G : Type*} [Group G]
    (g : ℝ×ℝ→G) (hg : g 0=1) (r : ℝ) (i j : MaskIndex) (flip : Bool)
    (L : List SampledReserveLetterDot) (n : ℕ) (hn : L.length≤n) :
    generalStreetInnerWordDot g r i j flip n (sampledReservePaddedParamsDot r i j flip L n hn) =
      sampledStreetListValueDot (L.map (sampledReserveLetterValueDot g r i j)) := by
  rw [generalStreetInnerWordDot,sampled_street_ordered_list_eq_dot]
  have hMap : List.ofFn (fun k : Fin n =>
      generalStreetBlockWordDot g r i j flip (sampledReservePaddedParamsDot r i j flip L n hn k)) =
      (sampledReservePaddedBlockListDot r i j flip L n).map (generalStreetBlockWordDot g r i j flip) := by
    change List.ofFn ((generalStreetBlockWordDot g r i j flip) ∘
      (sampledReservePaddedParamsDot r i j flip L n hn)) = _
    rw [←List.map_ofFn,sampled_reserve_padded_ofFn_dot]
  rw [hMap]
  unfold sampledReservePaddedBlockListDot
  rw [List.map_append,sampled_street_list_append_dot,List.map_map,List.map_replicate,
    generalStreet_block_zero_sampled_dot g hg,sampled_street_list_replicate_one_dot,generalStreetGroup_mulOne_dot]
  have heq : (generalStreetBlockWordDot g r i j flip) ∘ (sampledReserveLetterBlockDot r i j flip) =
      sampledReserveLetterValueDot g r i j := by
    funext l
    exact sampled_reserve_letter_block_eq_dot g hg r i j flip l
  rw [heq]

theorem sampled_reserve_pow2_minus_one_large_dot (n : ℕ) :
    n ≤ 2^(n+1)-1 := by
  have h : n+1≤2^(n+1) := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [pow_succ]
      omega
  omega

#print axioms sampled_maskArgs_coarse_first_dot
#print axioms sampled_maskArgs_coarse_second_dot
#print axioms generalStreet_signed_group_zero_sampled_dot
#print axioms generalStreet_block_single_slot_sampled_dot
#print axioms generalStreet_block_zero_sampled_dot
#print axioms sampled_reserve_letter_block_eq_dot
#print axioms sampled_street_ordered_list_eq_dot
#print axioms sampled_street_list_append_dot
#print axioms sampled_street_list_replicate_one_dot
#print axioms sampled_reserve_padded_length_dot
#print axioms sampled_reserve_padded_ofFn_dot
#print axioms sampled_reserve_literal_word_embedding_dot
#print axioms sampled_reserve_pow2_minus_one_large_dot
end Wigner.SupplementPV
