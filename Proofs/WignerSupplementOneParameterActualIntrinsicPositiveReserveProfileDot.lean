module

public import WignerSupplementOneParameterIntrinsicLoopProductDot
public import WignerSupplementOneParameterActualIntrinsicSampleIdentityLoopDot
public import WignerSupplementOneParameterActualCanonicalPhysicalWordRightColumnDot
public import Mathlib.Data.List.OfFn
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Set Filter Finset Wigner.SupplementPV Wigner.SupplementPV.AnalyticWordControlDot
open scoped BigOperators Ring

/-- Ignore the duplicate intrinsic single-axis sample label.
Retain the actual original inverse flag and affine time. -/
def oneParamIntrinsicAffineSignedLetterDot {J : Type*}
    (l : SampledAffineReserveLetterDot J) (z : J→ℝ) : Bool×ℝ :=
  (!l.inverse,(sampledAffineReserveLetter_eval_dot l z).arg)

theorem oneParamIntrinsicColumnLiteralLetters_eq_dot {d N : ℕ}
    (h : ℝ) (col : PureAxisColumnDot d N) (z : PureAxisColumnDot d N→ℝ) :
    (sampledColumnLiteralLettersDot h col).map (fun l=>oneParamIntrinsicAffineSignedLetterDot l z)=
      oneParamIntrinsicSamplePrefixDot h col++
      [(false,sampledPureAxisTimeDot h col.2),
        (true,sampledPureAxisTimeDot h col.2+sampledPureAxisTimeDot h col.2*z col)]++
      oneParamSignedWordInverseDot (oneParamIntrinsicSamplePrefixDot h col) := by
  let w := List.ofFn col.1.2
  have hNeg (k : PureAxisSampleDot N) :
      oneParamIntrinsicAffineSignedLetterDot (sampledFixedLetterDot h true k) z=
        (false,sampledPureAxisTimeDot h k) := by
    simp [oneParamIntrinsicAffineSignedLetterDot,sampledFixedLetterDot,sampledAffineReserveLetter_eval_dot]
  have hPos (k : PureAxisSampleDot N) :
      oneParamIntrinsicAffineSignedLetterDot (sampledFixedLetterDot h false k) z=
        (true,sampledPureAxisTimeDot h k) := by
    simp [oneParamIntrinsicAffineSignedLetterDot,sampledFixedLetterDot,sampledAffineReserveLetter_eval_dot]
  have hActive : oneParamIntrinsicAffineSignedLetterDot (sampledActiveLetterDot h col) z=
      (true,sampledPureAxisTimeDot h col.2+sampledPureAxisTimeDot h col.2*z col) := rfl
  change (((w.map (sampledFixedLetterDot h true)) ++
    [sampledFixedLetterDot h true col.2,sampledActiveLetterDot h col] ++
    w.reverse.map (sampledFixedLetterDot h false)).map
      (fun l=>oneParamIntrinsicAffineSignedLetterDot l z))=_
  simp only [List.map_append,List.map_map,Function.comp_def,List.map_cons,List.map_nil,hNeg,hPos,hActive]
  unfold oneParamIntrinsicSamplePrefixDot oneParamSignedWordInverseDot
  rw [← List.map_reverse,List.map_map]
  rfl

theorem oneParamIntrinsicColumnLiteralWord_eq_dot {G : Type*} [Group G] {d N : ℕ}
    (g : ℝ→G) (h : ℝ) (col : PureAxisColumnDot d N) (z : PureAxisColumnDot d N→ℝ) :
    oneParamSignedLineWordDot g ((sampledColumnLiteralLettersDot h col).map
      (fun l=>oneParamIntrinsicAffineSignedLetterDot l z))=
      oneParamIntrinsicSampleColumnLoopDot g h col (z col) := by
  rw [oneParamIntrinsicColumnLiteralLetters_eq_dot,oneParamSignedLineWord_append_dot,
    oneParamSignedLineWord_append_dot,oneParamSignedLineWord_inverse_dot]
  simp [oneParamSignedLineWordDot,oneParamSignedLineFactorDot,
    oneParamIntrinsicSampleColumnLoopDot,mul_assoc]

theorem oneParamIntrinsicCommonLiteralWord_eq_dot {G : Type*} [Group G] {d N : ℕ}
    (g : ℝ→G) (h : ℝ) (z : PureAxisColumnDot d N→ℝ) :
    oneParamSignedLineWordDot g ((sampledCommonLiteralLettersDot h).map
      (fun l=>oneParamIntrinsicAffineSignedLetterDot l z))=
      oneParamIntrinsicLoopProductDot (Finset.univ : Finset (PureAxisColumnDot d N)).toList
        (fun col=>oneParamIntrinsicSampleColumnLoopDot g h col) z := by
  let w := (Finset.univ : Finset (PureAxisColumnDot d N)).toList
  change oneParamSignedLineWordDot g ((w.flatMap (sampledColumnLiteralLettersDot h)).map
    (fun l=>oneParamIntrinsicAffineSignedLetterDot l z))=
      oneParamIntrinsicLoopProductDot w (fun col=>oneParamIntrinsicSampleColumnLoopDot g h col) z
  induction w with
  | nil => rfl
  | cons col w ih =>
    simp only [List.flatMap_cons,List.map_append,oneParamSignedLineWord_append_dot,
      oneParamIntrinsicColumnLiteralWord_eq_dot]
    rw [ih]
    rfl

theorem oneParamIntrinsicCommonLiteralWord_zero_dot {G : Type*} [Group G] {d N : ℕ}
    (g : ℝ→G) (h : ℝ) :
    oneParamSignedLineWordDot g ((sampledCommonLiteralLettersDot (d:=d) (N:=N) h).map
      (fun l=>oneParamIntrinsicAffineSignedLetterDot l 0))=1 := by
  rw [oneParamIntrinsicCommonLiteralWord_eq_dot]
  exact oneParamIntrinsicLoopProduct_zero_dot _ _ (fun col=>oneParamIntrinsicSampleColumnLoop_zero_dot g h col)

theorem oneParamIntrinsicCommonLiteralWord_axis_dot {G : Type*} [Group G] {d N : ℕ}
    (g : ℝ→G) (h : ℝ) (col : PureAxisColumnDot d N) (t : ℝ) :
    oneParamSignedLineWordDot g ((sampledCommonLiteralLettersDot h).map
      (fun l=>oneParamIntrinsicAffineSignedLetterDot l
        (t • (Pi.single col (1:ℝ) : PureAxisColumnDot d N→ℝ))))=
      oneParamIntrinsicSampleColumnLoopDot g h col t := by
  rw [oneParamIntrinsicCommonLiteralWord_eq_dot]
  exact oneParamIntrinsicLoopProduct_axis_dot _ _
    (fun col=>oneParamIntrinsicSampleColumnLoop_zero_dot g h col) col t
    (Finset.nodup_toList _) (Finset.mem_toList.mpr (Finset.mem_univ col))

/-- Exact one-axis inner positive block. flip=false is
fine+,coarse−,coarse+,fine−; flip=true reverses these signs.
Coarse positions are always slots 1 and 2, independently of the
positive fine/coarse ratio. -/
def oneParamIntrinsicReserveBlockSignDot (flip : Bool) (b : Fin 4) : Bool :=
  if b=0 ∨ b=2 then !flip else flip

def oneParamIntrinsicReserveBlockRateDot (τ ρ : ℝ) (b : Fin 4) : ℝ :=
  if b=1 ∨ b=2 then τ else τ*ρ

def oneParamIntrinsicReserveCoarseSlotDot (flip inverse : Bool) : Fin 4 :=
  if !inverse=flip then 1 else 2

theorem oneParamIntrinsicReserveCoarseSlot_sign_dot (flip inverse : Bool) :
    oneParamIntrinsicReserveBlockSignDot flip (oneParamIntrinsicReserveCoarseSlotDot flip inverse)= !inverse := by
  cases flip <;> cases inverse <;> decide

theorem oneParamIntrinsicReserveCoarseSlot_rate_dot (τ ρ : ℝ) (flip inverse : Bool) :
    oneParamIntrinsicReserveBlockRateDot τ ρ (oneParamIntrinsicReserveCoarseSlotDot flip inverse)=τ := by
  cases flip <;> cases inverse <;> simp [oneParamIntrinsicReserveBlockRateDot,oneParamIntrinsicReserveCoarseSlotDot]

/-- The canonical flat word retains the chronological order of
n genuine four-slot blocks. No sign or scale depends on the
actual affine loop coordinate z. -/
def oneParamIntrinsicReserveSignsDot (n : ℕ) (flip : Bool) : Fin (n*4)→Bool :=
  fun k=>oneParamIntrinsicReserveBlockSignDot flip ((finProdFinEquiv : Fin n×Fin 4≃Fin (n*4)).symm k).2

def oneParamIntrinsicReserveRatesDot (n : ℕ) (τ ρ : ℝ) : Fin (n*4)→ℝ :=
  fun k=>oneParamIntrinsicReserveBlockRateDot τ ρ ((finProdFinEquiv : Fin n×Fin 4≃Fin (n*4)).symm k).2

theorem oneParamIntrinsicReserveRates_nonneg_le_dot (n : ℕ) {τ ρ : ℝ}
    (hτ : 0<τ) (hρ : ρ∈Icc (0:ℝ) 1) (k : Fin (n*4)) :
    0≤oneParamIntrinsicReserveRatesDot n τ ρ k ∧ oneParamIntrinsicReserveRatesDot n τ ρ k≤τ := by
  unfold oneParamIntrinsicReserveRatesDot oneParamIntrinsicReserveBlockRateDot
  split
  · exact ⟨hτ.le,le_rfl⟩
  · exact ⟨mul_nonneg hτ.le hρ.1,mul_le_of_le_one_right hτ.le hρ.2⟩

/-- The physical scalar profile of one active intrinsic affine
letter divided by τ. On its actual selected coarse slot, the
rate τ returns exactly its original enlarged-frame time. -/
def oneParamIntrinsicReserveProfileDot {J : Type*} (n : ℕ) (τ : ℝ) (flip : Bool)
    (L : List (SampledAffineReserveLetterDot J)) (z : J→ℝ) : Fin (n*4)→ℝ := fun k=>
  let a := (finProdFinEquiv : Fin n×Fin 4≃Fin (n*4)).symm k
  if ha : a.1.val<L.length then
    let l := L[a.1.val]
    if a.2=oneParamIntrinsicReserveCoarseSlotDot flip l.inverse then
      (sampledAffineReserveLetter_eval_dot l z).arg/τ else 0
  else 0

def oneParamIntrinsicReserveProfileDirectionDot {J : Type*} [DecidableEq J]
    (n : ℕ) (τ : ℝ) (flip : Bool) (L : List (SampledAffineReserveLetterDot J))
    (j : J) : Fin (n*4)→ℝ := fun k=>
  let a := (finProdFinEquiv : Fin n×Fin 4≃Fin (n*4)).symm k
  if ha : a.1.val<L.length then
    let l := L[a.1.val]
    if a.2=oneParamIntrinsicReserveCoarseSlotDot flip l.inverse then
      sampledAffineLetterSlopeDot l j/τ else 0
  else 0

theorem oneParamIntrinsicReserveProfile_axis_dot {J : Type*} [DecidableEq J]
    (n : ℕ) (τ : ℝ) (flip : Bool) (L : List (SampledAffineReserveLetterDot J)) (j : J) (t : ℝ) :
    oneParamIntrinsicReserveProfileDot n τ flip L (t • (Pi.single j (1:ℝ) : J→ℝ))=
      oneParamIntrinsicReserveProfileDot n τ flip L 0+
        t • oneParamIntrinsicReserveProfileDirectionDot n τ flip L j := by
  funext k
  obtain ⟨⟨i,b⟩,rfl⟩ := (finProdFinEquiv : Fin n×Fin 4≃Fin (n*4)).surjective k
  simp only [oneParamIntrinsicReserveProfileDot,oneParamIntrinsicReserveProfileDirectionDot,
    Pi.add_apply,Pi.smul_apply,Equiv.symm_apply_apply,smul_eq_mul]
  by_cases ha : i.val<L.length
  · simp only [dite_eq_left ha]
    by_cases hb : b=oneParamIntrinsicReserveCoarseSlotDot flip L[i.val].inverse
    · simp only [ite_eq_left hb]
      rw [sampled_affine_letter_axis_arg_dot]
      ring
    · simp only [ite_eq_right hb,mul_zero,add_zero]
  · simp only [dite_eq_right ha,mul_zero,add_zero]

/-- The actual sample point stays in the unit physical cube; the
actual affine profile slopes also have sup norm at most one. -/
theorem oneParamIntrinsicReserveProfile_norm_dot {J : Type*}
    (n : ℕ) {τ : ℝ} (hτ : 0<τ) (flip : Bool) (L : List (SampledAffineReserveLetterDot J))
    (hBase : ∀ l∈L,|l.base|≤τ) :
    ‖oneParamIntrinsicReserveProfileDot n τ flip L 0‖≤1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro k
  let a := (finProdFinEquiv : Fin n×Fin 4≃Fin (n*4)).symm k
  by_cases ha : a.1.val<L.length
  · let l := L[a.1.val]
    have harg : (sampledAffineReserveLetter_eval_dot l 0).arg=l.base := by
      cases he : l.active <;> simp [sampledAffineReserveLetter_eval_dot,he]
    change ‖(if h : a.1.val<L.length then
      if a.2=oneParamIntrinsicReserveCoarseSlotDot flip L[a.1.val].inverse then
        (sampledAffineReserveLetter_eval_dot L[a.1.val] 0).arg/τ else 0 else 0)‖≤1
    simp only [dite_eq_left ha]
    change ‖(if a.2=oneParamIntrinsicReserveCoarseSlotDot flip l.inverse then
      (sampledAffineReserveLetter_eval_dot l 0).arg/τ else 0)‖≤1
    by_cases hb : a.2=oneParamIntrinsicReserveCoarseSlotDot flip l.inverse
    · rw [ite_eq_left hb,harg,Real.norm_eq_abs,abs_div,abs_of_pos hτ]
      exact (div_le_one hτ).mpr (hBase l (List.getElem_mem _))
    · simp [hb]
  · dsimp only [a] at ha
    simp only [oneParamIntrinsicReserveProfileDot,dite_eq_right ha,norm_zero,zero_le_one]

theorem oneParamIntrinsicReserveProfileDirection_norm_dot {J : Type*} [DecidableEq J]
    (n : ℕ) {τ : ℝ} (hτ : 0<τ) (flip : Bool) (L : List (SampledAffineReserveLetterDot J)) (j : J)
    (hSlope : ∀ l∈L,|sampledAffineLetterSlopeDot l j|≤τ) :
    ‖oneParamIntrinsicReserveProfileDirectionDot n τ flip L j‖≤1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro k
  let a := (finProdFinEquiv : Fin n×Fin 4≃Fin (n*4)).symm k
  by_cases ha : a.1.val<L.length
  · change ‖(if h : a.1.val<L.length then
      if a.2=oneParamIntrinsicReserveCoarseSlotDot flip L[a.1.val].inverse then
        sampledAffineLetterSlopeDot L[a.1.val] j/τ else 0 else 0)‖≤1
    simp only [dite_eq_left ha]
    by_cases hb : a.2=oneParamIntrinsicReserveCoarseSlotDot flip L[a.1.val].inverse
    · rw [ite_eq_left hb,Real.norm_eq_abs,abs_div,abs_of_pos hτ]
      exact (div_le_one hτ).mpr (hSlope _ (List.getElem_mem _))
    · simp [hb]
  · dsimp only [a] at ha
    simp only [oneParamIntrinsicReserveProfileDirectionDot,dite_eq_right ha,norm_zero,zero_le_one]

/-- Canonical flattening of actual four-slot chronological blocks. -/
theorem oneParamIntrinsicReserve_ofFn_mul_dot {α : Type*} (n : ℕ) (f : Fin (n*4)→α) :
    List.ofFn f=List.flatten (List.ofFn fun a : Fin n=>
      List.ofFn fun b : Fin 4=>f ((finProdFinEquiv : Fin n×Fin 4≃Fin (n*4)) (a,b))) := by
  rw [List.ofFn_mul]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext a
  apply congrArg List.ofFn
  funext b
  apply congrArg f
  apply Fin.ext
  change a.val*4+b.val=b.val+4*a.val
  omega

theorem oneParamIntrinsicSignedWord_flatten_dot {G : Type*} [Group G]
    (g : ℝ→G) (L : List (List (Bool×ℝ))) :
    oneParamSignedLineWordDot g L.flatten=(L.map (oneParamSignedLineWordDot g)).prod := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.flatten_cons,oneParamSignedLineWord_append_dot,ih]
    rfl

/-- One actual four-slot positive block with the two other times
zero is precisely the selected literal signed group factor. -/
theorem oneParamIntrinsicReserveBlock_single_dot {G : Type*} [Group G]
    (g : ℝ→G) (hg : g 0=1) {τ : ℝ} (hτ : 0<τ) (ρ : ℝ)
    (flip inverse : Bool) (s : ℝ) :
    oneParamSignedLineWordDot g (List.ofFn fun b : Fin 4=>
      (oneParamIntrinsicReserveBlockSignDot flip b,
        oneParamIntrinsicReserveBlockRateDot τ ρ b *
          (if b=oneParamIntrinsicReserveCoarseSlotDot flip inverse then s/τ else 0)))=
      oneParamSignedLineFactorDot g (!inverse,s) := by
  have hArg (b : Fin 4) :
      oneParamIntrinsicReserveBlockRateDot τ ρ b*
        (if b=oneParamIntrinsicReserveCoarseSlotDot flip inverse then s/τ else 0)=
      if b=oneParamIntrinsicReserveCoarseSlotDot flip inverse then s else 0 := by
    by_cases hb : b=oneParamIntrinsicReserveCoarseSlotDot flip inverse
    · subst b
      rw [oneParamIntrinsicReserveCoarseSlot_rate_dot]
      simp only [↓reduceIte]
      field_simp [hτ.ne']
    · simp [hb]
  simp only [hArg]
  cases flip <;> cases inverse <;>
    simp [oneParamIntrinsicReserveBlockSignDot,oneParamIntrinsicReserveCoarseSlotDot,
      List.ofFn_succ,oneParamSignedLineWordDot,oneParamSignedLineFactorDot,hg]

theorem oneParamIntrinsicReserveBlock_zero_dot {G : Type*} [Group G]
    (g : ℝ→G) (hg : g 0=1) (flip : Bool) :
    oneParamSignedLineWordDot g (List.ofFn fun b : Fin 4=>
      (oneParamIntrinsicReserveBlockSignDot flip b,(0:ℝ)))=1 := by
  cases flip <;> simp [oneParamIntrinsicReserveBlockSignDot,List.ofFn_succ,
    oneParamSignedLineWordDot,oneParamSignedLineFactorDot,hg]

/-- Signed group-list product on a mapped finite list, with its
noncommutative order retained. -/
theorem oneParamIntrinsicSignedWord_map_prod_eq_dot {G J : Type*} [Group G]
    (g : ℝ→G) (L : List J) (f : J→Bool×ℝ) :
    (L.map (fun l=>oneParamSignedLineFactorDot g (f l))).prod=
      oneParamSignedLineWordDot g (L.map f) := by
  induction L with
  | nil => rfl
  | cons l L ih =>
    change oneParamSignedLineFactorDot g (f l)*(L.map (fun l=>oneParamSignedLineFactorDot g (f l))).prod=
      oneParamSignedLineFactorDot g (f l)*oneParamSignedLineWordDot g (L.map f)
    rw [ih]

/-- Exact positive canonical reserve realizes every literal affine
single-line signed word with the same ordered four-slot blocks.
Unused blocks and all unused physical slots are genuine identity
factors. The block count may be any larger count, in particular
one common positive power-minus-one count chosen across ranks. -/
theorem oneParamIntrinsicReserveProfile_word_eq_dot {G J : Type*} [Group G]
    (g : ℝ→G) (hg : g 0=1) (n : ℕ) {τ : ℝ} (hτ : 0<τ) (ρ : ℝ) (flip : Bool)
    (L : List (SampledAffineReserveLetterDot J)) (hn : L.length≤n) (z : J→ℝ) :
    oneParamCanonicalPhysicalWordDot g (oneParamIntrinsicReserveSignsDot n flip)
      (oneParamIntrinsicReserveRatesDot n τ ρ) (oneParamIntrinsicReserveProfileDot n τ flip L z)=
      oneParamSignedLineWordDot g (L.map (fun l=>oneParamIntrinsicAffineSignedLetterDot l z)) := by
  let b := oneParamIntrinsicReserveSignsDot n flip
  let d := oneParamIntrinsicReserveRatesDot n τ ρ
  let x := oneParamIntrinsicReserveProfileDot n τ flip L z
  let block := fun a : Fin n=>List.ofFn fun j : Fin 4=>
    let k := (finProdFinEquiv : Fin n×Fin 4≃Fin (n*4)) (a,j)
    (b k,d k*x k)
  let ev := fun l : SampledAffineReserveLetterDot J=>
    oneParamSignedLineFactorDot g (oneParamIntrinsicAffineSignedLetterDot l z)
  have hBlock (a : Fin n) : oneParamSignedLineWordDot g (block a)=
      if ha : a.val<L.length then ev L[a.val] else 1 := by
    by_cases ha : a.val<L.length
    · let l := L[a.val]
      have hEq : block a=List.ofFn (fun j : Fin 4=>
          (oneParamIntrinsicReserveBlockSignDot flip j,
            oneParamIntrinsicReserveBlockRateDot τ ρ j*
              (if j=oneParamIntrinsicReserveCoarseSlotDot flip l.inverse then
                (sampledAffineReserveLetter_eval_dot l z).arg/τ else 0))) := by
        simp [block,b,d,x,oneParamIntrinsicReserveSignsDot,oneParamIntrinsicReserveRatesDot,
          oneParamIntrinsicReserveProfileDot,ha,l]
      rw [hEq,oneParamIntrinsicReserveBlock_single_dot g hg hτ ρ flip l.inverse]
      simp only [dite_eq_left ha,ev,l,oneParamIntrinsicAffineSignedLetterDot]
    · have hEq : block a=List.ofFn (fun j : Fin 4=>
          (oneParamIntrinsicReserveBlockSignDot flip j,(0:ℝ))) := by
        simp [block,b,d,x,oneParamIntrinsicReserveSignsDot,oneParamIntrinsicReserveRatesDot,
          oneParamIntrinsicReserveProfileDot,ha]
      rw [hEq,oneParamIntrinsicReserveBlock_zero_dot g hg flip]
      simp [ha]
  have hList : (List.ofFn block).map (oneParamSignedLineWordDot g)=
      L.map ev++List.replicate (n-L.length) 1 := by
    rw [List.map_ofFn]
    apply List.ext_getElem
    · simp [Nat.add_sub_of_le hn]
    · intro k hk₁ hk₂
      rw [List.getElem_ofFn,Function.comp_apply,hBlock]
      by_cases hk : k<L.length
      · have hk' : k<(L.map ev).length := by simpa only [List.length_map] using hk
        simp only [hk,dite_eq_left,List.getElem_append_left hk',List.getElem_map]
      · have hk' : (L.map ev).length≤k := by simpa only [List.length_map] using (Nat.le_of_not_gt hk)
        simp only [dite_eq_right hk,List.getElem_append_right hk',List.getElem_replicate]
  change oneParamCanonicalPhysicalWordDot g b d x=_
  have hCanonical : oneParamCanonicalPhysicalWordDot g b d x =
      oneParamSignedLineWordDot g (List.ofFn fun i : Fin (n*4)=>(b i,d i*x i)) := by
    simp only [oneParamCanonicalPhysicalWordDot,oneParamCoordinateWordTimesDot,
      oneParamCanonicalWordIndicesDot,List.map_ofFn,oneParamCanonicalScaleMap_apply_dot,Function.comp_def]
  rw [hCanonical,oneParamIntrinsicReserve_ofFn_mul_dot]
  change oneParamSignedLineWordDot g (List.ofFn block).flatten=_
  rw [oneParamIntrinsicSignedWord_flatten_dot,hList,List.prod_append,List.prod_replicate,one_pow,mul_one]
  exact oneParamIntrinsicSignedWord_map_prod_eq_dot g L (fun l=>oneParamIntrinsicAffineSignedLetterDot l z)

#print axioms oneParamIntrinsicColumnLiteralLetters_eq_dot
#print axioms oneParamIntrinsicColumnLiteralWord_eq_dot
#print axioms oneParamIntrinsicCommonLiteralWord_eq_dot
#print axioms oneParamIntrinsicCommonLiteralWord_zero_dot
#print axioms oneParamIntrinsicCommonLiteralWord_axis_dot
#print axioms oneParamIntrinsicReserveCoarseSlot_sign_dot
#print axioms oneParamIntrinsicReserveCoarseSlot_rate_dot
#print axioms oneParamIntrinsicReserveRates_nonneg_le_dot
#print axioms oneParamIntrinsicReserveProfile_axis_dot
#print axioms oneParamIntrinsicReserveProfile_norm_dot
#print axioms oneParamIntrinsicReserveProfileDirection_norm_dot
#print axioms oneParamIntrinsicReserve_ofFn_mul_dot
#print axioms oneParamIntrinsicSignedWord_flatten_dot
#print axioms oneParamIntrinsicReserveBlock_single_dot
#print axioms oneParamIntrinsicReserveBlock_zero_dot
#print axioms oneParamIntrinsicSignedWord_map_prod_eq_dot
#print axioms oneParamIntrinsicReserveProfile_word_eq_dot

end Wigner.Supplement51.Parametric
