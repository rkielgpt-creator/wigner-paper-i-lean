module

public import WignerSupplementActualOrderedSampledReserveEmbeddingDot
public import WignerSupplementOneParameterIntrinsicLoopProductDot
public import WignerSupplementActualIntrinsicNormalizedPureFieldsDot
public import WignerSupplementActualStreetLiteralAugmentedMatrixWordDot
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Tactic.Group

@[expose] public section
noncomputable section
namespace Wigner.SupplementPV
open WignerPaperISteinStreet Wigner.SupplementPV.AnalyticWordControlDot Wigner.Supplement51.Parametric Flandrin.Graph
open scoped BigOperators

/-- The original central additive coordinates form a genuine
group with the actual original group, without introducing any
faithful matrix model. This is merely the multiplicative type
tag on the exact physical additive ℝ² coordinates. -/
abbrev IntrinsicStreetAugmentedGroupDot (G : Type*) := G×Multiplicative (ℝ×ℝ)

def intrinsicStreetAugmentDot {G : Type*} (z : GeneralStreetSpaceDot G) :
    IntrinsicStreetAugmentedGroupDot G := (z.1,Multiplicative.ofAdd z.2)

theorem intrinsicStreetAugment_one_dot {G : Type*} [Group G] :
    intrinsicStreetAugmentDot (generalStreetGroupOneDot : GeneralStreetSpaceDot G)=1 := rfl

theorem intrinsicStreetAugment_mul_dot {G : Type*} [Group G]
    (a b : GeneralStreetSpaceDot G) :
    intrinsicStreetAugmentDot (generalStreetGroupMulDot a b)=
      intrinsicStreetAugmentDot a*intrinsicStreetAugmentDot b := rfl

theorem intrinsicStreetAugment_inv_dot {G : Type*} [Group G]
    (a : GeneralStreetSpaceDot G) :
    intrinsicStreetAugmentDot (generalStreetGroupInvDot a)=(intrinsicStreetAugmentDot a)⁻¹ := rfl

theorem intrinsicStreetAugment_list_eq_dot {G : Type*} [Group G]
    (L : List (GeneralStreetSpaceDot G)) :
    intrinsicStreetAugmentDot (sampledStreetListValueDot L)=(L.map intrinsicStreetAugmentDot).prod := by
  induction L with
  | nil => exact intrinsicStreetAugment_one_dot
  | cons a L ih =>
    change intrinsicStreetAugmentDot (generalStreetGroupMulDot a (sampledStreetListValueDot L))=
      intrinsicStreetAugmentDot a*(L.map intrinsicStreetAugmentDot).prod
    rw [intrinsicStreetAugment_mul_dot,ih]

/-- Original sampled pure axis curve in the actual augmented
group, retaining exact coarse dyadic scale and physical order. -/
def intrinsicStreetCoarseGroupCurveDot {G : Type*} [Group G] (g : ℝ×ℝ→G)
    (swapped : Bool) (r : ℝ) (i j : MaskIndex) (axis : Bool) (t : ℝ) :
    IntrinsicStreetAugmentedGroupDot G :=
  intrinsicStreetAugmentDot (sampledCoarseAugmentedAtomDot g r i j
    (sampledPhysicalOrderAxisDot swapped axis) t)

/-- Actual signed affine sample letter in an arbitrary genuine
group, with its original intrinsic axis. True/inverse flags
are not a time reflection. -/
def intrinsicSampleAffineGroupValueDot {H J : Type*} [Group H]
    (Z : Bool→ℝ→H) (l : SampledAffineReserveLetterDot J) (z : J→ℝ) : H :=
  if l.inverse then (Z l.axis (sampledAffineReserveLetter_eval_dot l z).arg)⁻¹
  else Z l.axis (sampledAffineReserveLetter_eval_dot l z).arg

theorem intrinsicStreetCoarseAffineLetter_eq_dot {G J : Type*} [Group G]
    (g : ℝ×ℝ→G) (swapped : Bool) (r : ℝ) (i j : MaskIndex)
    (l : SampledAffineReserveLetterDot J) (z : J→ℝ) :
    intrinsicStreetAugmentDot (sampledReserveLetterValueDot g r i j
      (sampledAffineReserveLetter_eval_dot (sampledAffineReserveOrderDot swapped l) z))=
      intrinsicSampleAffineGroupValueDot (intrinsicStreetCoarseGroupCurveDot g swapped r i j) l z := by
  rcases l with ⟨axis,inverse,base,active⟩
  cases inverse
  · rfl
  · exact intrinsicStreetAugment_inv_dot _

/-- Finite ordered inverse prefix of actual sampled X/Y²
group factors. The true inverse word is the reversed
positive prefix, with the actual noncommutative order. -/
def intrinsicSampledTwoAxisPrefixGroupDot {H : Type*} [Group H] {N : ℕ}
    (Z : Bool→ℝ→H) (h : ℝ) (L : List (PureAxisSampleDot N)) : H :=
  (L.map (fun k=>(Z k.1 (sampledPureAxisTimeDot h k))⁻¹)).prod

theorem intrinsicSampledTwoAxisPrefix_inv_dot {H : Type*} [Group H] {N : ℕ}
    (Z : Bool→ℝ→H) (h : ℝ) (L : List (PureAxisSampleDot N)) :
    (intrinsicSampledTwoAxisPrefixGroupDot Z h L)⁻¹ =
      (L.reverse.map (fun k=>Z k.1 (sampledPureAxisTimeDot h k))).prod := by
  induction L with
  | nil => simp [intrinsicSampledTwoAxisPrefixGroupDot]
  | cons k L ih =>
    change ((Z k.1 (sampledPureAxisTimeDot h k))⁻¹*intrinsicSampledTwoAxisPrefixGroupDot Z h L)⁻¹=_
    rw [mul_inv_rev,inv_inv,ih,List.reverse_cons,List.map_append,List.prod_append]
    simp

def intrinsicSampledTwoAxisColumnLoopDot {H : Type*} [Group H] {d N : ℕ}
    (Z : Bool→ℝ→H) (h : ℝ) (k : PureAxisColumnDot d N) (u : ℝ) : H :=
  let s := sampledPureAxisTimeDot h k.2
  let P := intrinsicSampledTwoAxisPrefixGroupDot Z h (List.ofFn k.1.2)
  ((P*(Z k.2.1 s)⁻¹)*Z k.2.1 (s+s*u))*P⁻¹

theorem intrinsicSampledTwoAxisColumnLoop_zero_dot {H : Type*} [Group H] {d N : ℕ}
    (Z : Bool→ℝ→H) (h : ℝ) (k : PureAxisColumnDot d N) :
    intrinsicSampledTwoAxisColumnLoopDot Z h k 0=1 := by
  simp only [intrinsicSampledTwoAxisColumnLoopDot,mul_zero,add_zero]
  group

theorem intrinsicSampledTwoAxisColumnLiteral_prod_dot {H : Type*} [Group H] {d N : ℕ}
    (Z : Bool→ℝ→H) (h : ℝ) (k : PureAxisColumnDot d N) (z : PureAxisColumnDot d N→ℝ) :
    ((sampledColumnLiteralLettersDot h k).map (fun l=>intrinsicSampleAffineGroupValueDot Z l z)).prod=
      intrinsicSampledTwoAxisColumnLoopDot Z h k (z k) := by
  let ev := fun l=>intrinsicSampleAffineGroupValueDot Z l z
  let L := List.ofFn k.1.2
  have hNeg (j : PureAxisSampleDot N) :
      ev (sampledFixedLetterDot h true j)=(Z j.1 (sampledPureAxisTimeDot h j))⁻¹ := by
    simp [ev,intrinsicSampleAffineGroupValueDot,sampledFixedLetterDot,sampledAffineReserveLetter_eval_dot]
  have hPos (j : PureAxisSampleDot N) :
      ev (sampledFixedLetterDot h false j)=Z j.1 (sampledPureAxisTimeDot h j) := by
    simp [ev,intrinsicSampleAffineGroupValueDot,sampledFixedLetterDot,sampledAffineReserveLetter_eval_dot]
  have hAct : ev (sampledActiveLetterDot h k)=Z k.2.1
      (sampledPureAxisTimeDot h k.2+sampledPureAxisTimeDot h k.2*z k) := rfl
  change (((L.map (sampledFixedLetterDot h true))++
    [sampledFixedLetterDot h true k.2,sampledActiveLetterDot h k]++
    L.reverse.map (sampledFixedLetterDot h false)).map ev).prod=_
  simp only [List.map_append,List.prod_append,List.map_map,Function.comp_def,
    List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,hNeg,hPos,hAct]
  rw [show (L.map (fun j=>(Z j.1 (sampledPureAxisTimeDot h j))⁻¹)).prod=
      intrinsicSampledTwoAxisPrefixGroupDot Z h L from rfl,
    ←intrinsicSampledTwoAxisPrefix_inv_dot Z h L]
  simp only [intrinsicSampledTwoAxisColumnLoopDot,L,mul_assoc]

def intrinsicSampledTwoAxisCommonLoopDot {H : Type*} [Group H] {d N : ℕ}
    (Z : Bool→ℝ→H) (h : ℝ) (z : PureAxisColumnDot d N→ℝ) : H :=
  oneParamIntrinsicLoopProductDot (Finset.univ : Finset (PureAxisColumnDot d N)).toList
    (fun k=>intrinsicSampledTwoAxisColumnLoopDot Z h k) z

theorem intrinsicSampledTwoAxisCommonLoop_zero_dot {H : Type*} [Group H] {d N : ℕ}
    (Z : Bool→ℝ→H) (h : ℝ) :
    intrinsicSampledTwoAxisCommonLoopDot (d:=d) (N:=N) Z h 0=1 :=
  oneParamIntrinsicLoopProduct_zero_dot _ _
    (fun k=>intrinsicSampledTwoAxisColumnLoop_zero_dot Z h k)

theorem intrinsicSampledTwoAxisCommonLoop_axis_dot {H : Type*} [Group H] {d N : ℕ}
    (Z : Bool→ℝ→H) (h : ℝ) (k : PureAxisColumnDot d N) (t : ℝ) :
    intrinsicSampledTwoAxisCommonLoopDot Z h (t • (Pi.single k (1:ℝ) : PureAxisColumnDot d N→ℝ))=
      intrinsicSampledTwoAxisColumnLoopDot Z h k t :=
  oneParamIntrinsicLoopProduct_axis_dot _ _
    (fun k=>intrinsicSampledTwoAxisColumnLoop_zero_dot Z h k) k t
    (Finset.nodup_toList _) (Finset.mem_toList.mpr (Finset.mem_univ k))

/-- Literal common positive reserve embedding, now as a true
identity of the original augmented group, not a representation
into matrices. The previous exact physical ordered padding
already proves the actual positive block layout. Retain the
same mask indices for either physical coordinate order. -/
theorem intrinsicStreetOrderedPositiveReserve_commonLoop_eq_dot {G : Type*} [Group G] {d N : ℕ}
    (g : ℝ×ℝ→G) (hg : g 0=1) (swapped : Bool) (r : ℝ) (i j : MaskIndex)
    (flip : Bool) (h : ℝ) (z : PureAxisColumnDot d N→ℝ) :
    intrinsicStreetAugmentDot (generalStreetInnerWordDot g r i j flip
      (sampledCommonReserveCountDot (d:=d) (N:=N) h)
      (sampledOrderedCommonReserveParamsDot swapped h r i j flip z)) =
      intrinsicSampledTwoAxisCommonLoopDot (intrinsicStreetCoarseGroupCurveDot g swapped r i j) h z := by
  have hLen : (sampledOrderedCommonLiteralLettersDot (d:=d) (N:=N) swapped h).length≤
      sampledCommonReserveCountDot (d:=d) (N:=N) h := by
    rw [sampled_ordered_common_literal_length_dot]
    exact sampled_reserve_pow2_minus_one_large_dot _
  rw [sampledOrderedCommonReserveParamsDot,
    sampled_affine_reserve_params_eq_padded_dot r i j flip _ _ hLen z,
    sampled_reserve_literal_word_embedding_dot g hg,intrinsicStreetAugment_list_eq_dot]
  let Z := intrinsicStreetCoarseGroupCurveDot g swapped r i j
  let w := (Finset.univ : Finset (PureAxisColumnDot d N)).toList
  simp only [sampledOrderedCommonLiteralLettersDot,sampledCommonLiteralLettersDot,
    List.map_map,Function.comp_def,intrinsicStreetCoarseAffineLetter_eq_dot]
  change ((w.flatMap (sampledColumnLiteralLettersDot h)).map
    (fun l=>intrinsicSampleAffineGroupValueDot Z l z)).prod=
      oneParamIntrinsicLoopProductDot w (fun k=>intrinsicSampledTwoAxisColumnLoopDot Z h k) z
  induction w with
  | nil => rfl
  | cons k w ih =>
    simp only [List.flatMap_cons,List.map_append,List.prod_append,
      intrinsicSampledTwoAxisColumnLiteral_prod_dot]
    rw [ih]; rfl

/-- Exact scale reparametrization of the same actual group
loop. If the physical coarse curve is the same enlarged
curve at τ times its argument, the literal physical mesh
h/τ is precisely the enlarged sample mesh h, including the
slope h·k of each affine active sample. -/
theorem intrinsicSampledTwoAxisColumnLoop_tau_eq_dot {H : Type*} [Group H] {d N : ℕ}
    (Z Z' : Bool→ℝ→H) {τ : ℝ} (hτ : 0<τ)
    (hZ : ∀ axis t,Z axis t=Z' axis (τ*t))
    (h : ℝ) (k : PureAxisColumnDot d N) (u : ℝ) :
    intrinsicSampledTwoAxisColumnLoopDot Z (h/τ) k u=
      intrinsicSampledTwoAxisColumnLoopDot Z' h k u := by
  have ht (j : PureAxisSampleDot N) :
      τ*sampledPureAxisTimeDot (h/τ) j=sampledPureAxisTimeDot h j := by
    unfold sampledPureAxisTimeDot
    field_simp [hτ.ne']
  have hPre : intrinsicSampledTwoAxisPrefixGroupDot Z (h/τ) (List.ofFn k.1.2)=
      intrinsicSampledTwoAxisPrefixGroupDot Z' h (List.ofFn k.1.2) := by
    unfold intrinsicSampledTwoAxisPrefixGroupDot
    apply congrArg List.prod
    apply List.map_congr_left
    intro j _
    rw [hZ,ht]
  have hActive : τ*(sampledPureAxisTimeDot (h/τ) k.2+
      sampledPureAxisTimeDot (h/τ) k.2*u)=
      sampledPureAxisTimeDot h k.2+sampledPureAxisTimeDot h k.2*u := by
    calc
      _ = τ*sampledPureAxisTimeDot (h/τ) k.2+
          (τ*sampledPureAxisTimeDot (h/τ) k.2)*u := by ring
      _ = _ := by simp only [ht]
  simp only [intrinsicSampledTwoAxisColumnLoopDot,hPre,hZ,ht,hActive]

/-- The true two original augmented generating curves. The
second half has center half of its physical second-axis
time; its actual square has exactly the full center. For
the transposed physical order exchange only the central
coordinates, never the triangular dyadic indices. -/
def intrinsicStreetAugmentedFirstCurveDot {G : Type*} (X : ℝ→G) (swapped : Bool) (t : ℝ) :
    IntrinsicStreetAugmentedGroupDot G :=
  (X t,Multiplicative.ofAdd (if swapped then (0,t) else (t,0)))

def intrinsicStreetAugmentedHalfCurveDot {G : Type*} (Y : ℝ→G) (swapped : Bool) (t : ℝ) :
    IntrinsicStreetAugmentedGroupDot G :=
  (Y t,Multiplicative.ofAdd (if swapped then (t/2,0) else (0,t/2)))

theorem intrinsicStreetCoarseGroupCurve_pure_eq_dot {G : Type*} [Group G]
    (X Y : ℝ→G) (hX : X 0=1) (hY : Y 0=1)
    (swapped : Bool) (r : ℝ) (i j : MaskIndex) (axis : Bool) (t : ℝ) :
    let δ := sampledCoarseAxisScaleDot (sampledPhysicalOrderAxisDot swapped true) r i j
    let η := sampledCoarseAxisScaleDot (sampledPhysicalOrderAxisDot swapped false) r i j
    intrinsicStreetCoarseGroupCurveDot (paperStreetActualProductCurveDot X Y swapped) swapped r i j axis t =
      intrinsicSelectedPureCurveDot (intrinsicStreetAugmentedFirstCurveDot X swapped)
        (intrinsicStreetAugmentedHalfCurveDot Y swapped) δ η axis t := by
  cases swapped with
  | false =>
    cases axis with
    | false =>
      let a := sampledCoarseAxisScaleDot false r i j*t
      apply Prod.ext
      · change Y a*X 0*Y a=Y a*Y a
        simp [hX]
      · change Multiplicative.ofAdd ((0,a):ℝ×ℝ)=
          Multiplicative.ofAdd ((0,a/2)+(0,a/2):ℝ×ℝ)
        apply congrArg Multiplicative.ofAdd
        apply Prod.ext <;> simp [add_halves]
    | true =>
      let a := sampledCoarseAxisScaleDot true r i j*t
      apply Prod.ext
      · change Y 0*X a*Y 0=X a
        simp [hY]
      · rfl
  | true =>
    cases axis with
    | false =>
      let a := sampledCoarseAxisScaleDot true r i j*t
      apply Prod.ext
      · change Y a*X 0*Y a=Y a*Y a
        simp [hX]
      · change Multiplicative.ofAdd ((a,0):ℝ×ℝ)=
          Multiplicative.ofAdd ((a/2,0)+(a/2,0):ℝ×ℝ)
        apply congrArg Multiplicative.ofAdd
        apply Prod.ext <;> simp [add_halves]
    | true =>
      let a := sampledCoarseAxisScaleDot false r i j*t
      apply Prod.ext
      · change Y 0*X a*Y 0=X a
        simp [hY]
      · rfl

/-- The actual coarse group factor at the physical argument is
the true enlarged-frame pure X or Y² at τ times that argument. -/
theorem intrinsicStreetCoarseGroupCurve_tau_eq_dot {G : Type*} [Group G]
    (X Y : ℝ→G) (hX : X 0=1) (hY : Y 0=1)
    (swapped : Bool) (r : ℝ) (i j : MaskIndex) {τ : ℝ} (hτ : 0<τ)
    (axis : Bool) (t : ℝ) :
    let δ := sampledCoarseAxisScaleDot (sampledPhysicalOrderAxisDot swapped true) r i j
    let η := sampledCoarseAxisScaleDot (sampledPhysicalOrderAxisDot swapped false) r i j
    intrinsicStreetCoarseGroupCurveDot (paperStreetActualProductCurveDot X Y swapped) swapped r i j axis t =
      intrinsicSelectedPureCurveDot (intrinsicStreetAugmentedFirstCurveDot X swapped)
        (intrinsicStreetAugmentedHalfCurveDot Y swapped) (δ/τ) (η/τ) axis (τ*t) := by
  let δ := sampledCoarseAxisScaleDot (sampledPhysicalOrderAxisDot swapped true) r i j
  let η := sampledCoarseAxisScaleDot (sampledPhysicalOrderAxisDot swapped false) r i j
  have hδ : δ/τ*(τ*t)=δ*t := by field_simp [hτ.ne']
  have hη : η/τ*(τ*t)=η*t := by field_simp [hτ.ne']
  rw [intrinsicStreetCoarseGroupCurve_pure_eq_dot X Y hX hY swapped r i j axis t]
  change intrinsicSelectedPureCurveDot (intrinsicStreetAugmentedFirstCurveDot X swapped)
      (intrinsicStreetAugmentedHalfCurveDot Y swapped) δ η axis t=_
  change _ = intrinsicSelectedPureCurveDot (intrinsicStreetAugmentedFirstCurveDot X swapped) (intrinsicStreetAugmentedHalfCurveDot Y swapped) (δ/τ) (η/τ) axis (τ*t)
  cases axis <;> simp [intrinsicSelectedPureCurveDot,hδ,hη]

/-- At the actual positive reserve affine sample, the full
word is identity; in any active original sample coordinate
the actual group word is precisely the corresponding
enlarged-frame mixed-axis identity loop. Both physical
coordinate orders and true central factors are literal.
No differentiability or rank assumption is needed for
these exact group equalities. -/
theorem intrinsicStreetOrderedPositiveReserve_tau_sample_dot {G : Type*} [Group G] {d N : ℕ}
    (X Y : ℝ→G) (hX : X 0=1) (hY : Y 0=1)
    (swapped : Bool) (r : ℝ) (i j : MaskIndex) (flip : Bool)
    (h : ℝ) {τ : ℝ} (hτ : 0<τ) :
    let g := paperStreetActualProductCurveDot X Y swapped
    let δ := sampledCoarseAxisScaleDot (sampledPhysicalOrderAxisDot swapped true) r i j
    let η := sampledCoarseAxisScaleDot (sampledPhysicalOrderAxisDot swapped false) r i j
    let Z := intrinsicSelectedPureCurveDot (intrinsicStreetAugmentedFirstCurveDot X swapped)
      (intrinsicStreetAugmentedHalfCurveDot Y swapped) (δ/τ) (η/τ)
    let n := sampledCommonReserveCountDot (d:=d) (N:=N) (h/τ)
    let p := sampledOrderedCommonReserveParamsDot (d:=d) (N:=N) swapped (h/τ) r i j flip
    let W := fun z=>intrinsicStreetAugmentDot (generalStreetInnerWordDot g r i j flip n z)
    W (p 0)=1 ∧ ∀ k : PureAxisColumnDot d N,∀ u : ℝ,
      W (p (u • (Pi.single k (1:ℝ) : PureAxisColumnDot d N→ℝ)))=
        intrinsicSampledTwoAxisColumnLoopDot Z h k u := by
  let g := paperStreetActualProductCurveDot X Y swapped
  let δ := sampledCoarseAxisScaleDot (sampledPhysicalOrderAxisDot swapped true) r i j
  let η := sampledCoarseAxisScaleDot (sampledPhysicalOrderAxisDot swapped false) r i j
  let Z := intrinsicSelectedPureCurveDot (intrinsicStreetAugmentedFirstCurveDot X swapped)
    (intrinsicStreetAugmentedHalfCurveDot Y swapped) (δ/τ) (η/τ)
  let Z₀ := intrinsicStreetCoarseGroupCurveDot g swapped r i j
  let n := sampledCommonReserveCountDot (d:=d) (N:=N) (h/τ)
  let p := sampledOrderedCommonReserveParamsDot (d:=d) (N:=N) swapped (h/τ) r i j flip
  let W := fun z=>intrinsicStreetAugmentDot (generalStreetInnerWordDot g r i j flip n z)
  have hg : g 0=1 := by cases swapped <;> simp [g,paperStreetActualProductCurveDot,hX,hY]
  have hZ (axis : Bool) (t : ℝ) : Z₀ axis t=Z axis (τ*t) :=
    intrinsicStreetCoarseGroupCurve_tau_eq_dot X Y hX hY swapped r i j hτ axis t
  have hEq (z : PureAxisColumnDot d N→ℝ) :
      W (p z)=intrinsicSampledTwoAxisCommonLoopDot Z₀ (h/τ) z :=
    intrinsicStreetOrderedPositiveReserve_commonLoop_eq_dot g hg swapped r i j flip (h/τ) z
  refine ⟨(hEq 0).trans (intrinsicSampledTwoAxisCommonLoop_zero_dot Z₀ (h/τ)),?_⟩
  intro k u
  change W (p (u • (Pi.single k (1:ℝ) : PureAxisColumnDot d N→ℝ)))=intrinsicSampledTwoAxisColumnLoopDot Z h k u
  rw [hEq,intrinsicSampledTwoAxisCommonLoop_axis_dot]
  exact intrinsicSampledTwoAxisColumnLoop_tau_eq_dot Z₀ Z hτ hZ h k u

#print axioms intrinsicStreetAugment_one_dot
#print axioms intrinsicStreetAugment_mul_dot
#print axioms intrinsicStreetAugment_inv_dot
#print axioms intrinsicStreetAugment_list_eq_dot
#print axioms intrinsicStreetCoarseAffineLetter_eq_dot
#print axioms intrinsicSampledTwoAxisPrefix_inv_dot
#print axioms intrinsicSampledTwoAxisColumnLoop_zero_dot
#print axioms intrinsicSampledTwoAxisColumnLiteral_prod_dot
#print axioms intrinsicSampledTwoAxisCommonLoop_zero_dot
#print axioms intrinsicSampledTwoAxisCommonLoop_axis_dot
#print axioms intrinsicStreetOrderedPositiveReserve_commonLoop_eq_dot
#print axioms intrinsicSampledTwoAxisColumnLoop_tau_eq_dot
#print axioms intrinsicStreetCoarseGroupCurve_pure_eq_dot
#print axioms intrinsicStreetCoarseGroupCurve_tau_eq_dot
#print axioms intrinsicStreetOrderedPositiveReserve_tau_sample_dot

end Wigner.SupplementPV
