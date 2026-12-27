module

public import WignerSupplementActualSampledMatrixCentralPositiveReserveDot
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section
noncomputable section
open Set
open scoped BigOperators

namespace Wigner.SupplementPV
open Wigner.SupplementPV.AnalyticWordControlDot WignerPaperISteinStreet Flandrin.Graph

def sampledAffineLetterSlopeDot {J : Type*} [DecidableEq J]
    (l : SampledAffineReserveLetterDot J) (k : J) : ℝ :=
  match l.active with
  | none => 0
  | some a => if a.1=k then a.2 else 0

theorem sampled_affine_letter_axis_arg_dot {J : Type*} [DecidableEq J]
    (l : SampledAffineReserveLetterDot J) (k : J) (t : ℝ) :
    (sampledAffineReserveLetter_eval_dot l (t • (Pi.single k (1:ℝ) : J→ℝ))).arg =
      (sampledAffineReserveLetter_eval_dot l 0).arg+t*sampledAffineLetterSlopeDot l k := by
  rcases l with ⟨axis,inverse,base,active⟩
  cases active with
  | none => simp [sampledAffineReserveLetter_eval_dot,sampledAffineLetterSlopeDot]
  | some a =>
    by_cases hk : a.1=k <;>
      simp [sampledAffineReserveLetter_eval_dot,sampledAffineLetterSlopeDot,Pi.smul_apply,
        hk,smul_eq_mul,mul_comm]

theorem sampled_physical_axis_add_smul_dot (axis : Bool) (x t y : ℝ) :
    sampledPhysicalAxisParamDot axis (x+t*y) =
      sampledPhysicalAxisParamDot axis x+t•sampledPhysicalAxisParamDot axis y := by
  cases axis <;> simp [sampledPhysicalAxisParamDot,smul_eq_mul]

theorem sampled_physical_axis_norm_dot (axis : Bool) (t : ℝ) :
    ‖sampledPhysicalAxisParamDot axis t‖=|t| := by
  cases axis
  · change max ‖(0:ℝ)‖ ‖t‖=|t|
    rw [norm_zero,Real.norm_eq_abs,max_eq_right (abs_nonneg t)]
  · change max ‖t‖ ‖(0:ℝ)‖=|t|
    rw [norm_zero,Real.norm_eq_abs,max_eq_left (abs_nonneg t)]

def sampledAffineLetterBlockDirectionDot {J : Type*} [DecidableEq J]
    (r : ℝ) (i j : MaskIndex) (flip : Bool)
    (l : SampledAffineReserveLetterDot J) (k : J) : GeneralStreetBlockParamDot :=
  Pi.single (sampledReserveSlotDot r i j flip (sampledAffineReserveLetter_eval_dot l 0))
    (sampledPhysicalAxisParamDot l.axis (sampledAffineLetterSlopeDot l k))

/-- One literal block depends affinely on each original loop axis.
Its actual signed/axis slot is fixed; changing the argument never
changes the prescribed block orientation. -/
theorem sampled_affine_letter_block_axis_dot {J : Type*} [DecidableEq J]
    (r : ℝ) (i j : MaskIndex) (flip : Bool)
    (l : SampledAffineReserveLetterDot J) (k : J) (t : ℝ) :
    sampledReserveLetterBlockDot r i j flip
        (sampledAffineReserveLetter_eval_dot l (t • (Pi.single k (1:ℝ) : J→ℝ))) =
      sampledReserveLetterBlockDot r i j flip (sampledAffineReserveLetter_eval_dot l 0) +
        t • sampledAffineLetterBlockDirectionDot r i j flip l k := by
  let slot := sampledReserveSlotDot r i j flip (sampledAffineReserveLetter_eval_dot l 0)
  change (Pi.single slot (sampledPhysicalAxisParamDot l.axis
    (sampledAffineReserveLetter_eval_dot l (t • (Pi.single k (1:ℝ) : J→ℝ))).arg) : GeneralStreetBlockParamDot) =
    (Pi.single slot (sampledPhysicalAxisParamDot l.axis
      (sampledAffineReserveLetter_eval_dot l 0).arg) : GeneralStreetBlockParamDot) +
      t • (Pi.single slot (sampledPhysicalAxisParamDot l.axis (sampledAffineLetterSlopeDot l k)) :
        GeneralStreetBlockParamDot)
  rw [sampled_affine_letter_axis_arg_dot,sampled_physical_axis_add_smul_dot]
  funext a
  by_cases ha : a=slot
  · subst a
    simp
  · simp [ha]

theorem sampled_affine_letter_block_direction_norm_dot {J : Type*} [DecidableEq J]
    (r : ℝ) (i j : MaskIndex) (flip : Bool)
    (l : SampledAffineReserveLetterDot J) (k : J) (h : |sampledAffineLetterSlopeDot l k|≤1) :
    ‖sampledAffineLetterBlockDirectionDot r i j flip l k‖≤1 := by
  let slot := sampledReserveSlotDot r i j flip (sampledAffineReserveLetter_eval_dot l 0)
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro a
  by_cases ha : a=slot
  · subst a
    change ‖(Pi.single slot (sampledPhysicalAxisParamDot l.axis
      (sampledAffineLetterSlopeDot l k)) : GeneralStreetBlockParamDot) slot‖≤1
    simpa only [Pi.single_eq_same,sampled_physical_axis_norm_dot] using h
  · change ‖(Pi.single slot (sampledPhysicalAxisParamDot l.axis
      (sampledAffineLetterSlopeDot l k)) : GeneralStreetBlockParamDot) a‖≤1
    simp [ha]

theorem sampled_reserve_letter_block_norm_dot
    (r : ℝ) (i j : MaskIndex) (flip : Bool) (l : SampledReserveLetterDot)
    {R : ℝ} (hR : 0≤R) (h : |l.arg|≤R) : ‖sampledReserveLetterBlockDot r i j flip l‖≤R := by
  let slot := sampledReserveSlotDot r i j flip l
  apply (pi_norm_le_iff_of_nonneg hR).mpr
  intro a
  by_cases ha : a=slot
  · subst a
    change ‖(Pi.single slot (sampledPhysicalAxisParamDot l.axis l.arg) : GeneralStreetBlockParamDot) slot‖≤R
    simpa only [Pi.single_eq_same,sampled_physical_axis_norm_dot] using h
  · change ‖(Pi.single slot (sampledPhysicalAxisParamDot l.axis l.arg) : GeneralStreetBlockParamDot) a‖≤R
    simpa only [Pi.single_eq_of_ne ha,norm_zero] using hR

def sampledAffineReserveParamsDot {J : Type*}
    (r : ℝ) (i j : MaskIndex) (flip : Bool)
    (L : List (SampledAffineReserveLetterDot J)) (n : ℕ) (z : J→ℝ) :
    Fin n→GeneralStreetBlockParamDot :=
  fun a => if ha : a.val<L.length then
    sampledReserveLetterBlockDot r i j flip (sampledAffineReserveLetter_eval_dot L[a.val] z) else 0

def sampledAffineReserveDirectionDot {J : Type*} [DecidableEq J]
    (r : ℝ) (i j : MaskIndex) (flip : Bool)
    (L : List (SampledAffineReserveLetterDot J)) (n : ℕ) (k : J) :
    Fin n→GeneralStreetBlockParamDot :=
  fun a => if ha : a.val<L.length then sampledAffineLetterBlockDirectionDot r i j flip L[a.val] k else 0

/-- The actual padded parameter map is the fixed affine map of its
literal affine letter list, with the padding identically zero. -/
theorem sampled_affine_reserve_params_eq_padded_dot {J : Type*}
    (r : ℝ) (i j : MaskIndex) (flip : Bool)
    (L : List (SampledAffineReserveLetterDot J)) (n : ℕ) (hn : L.length≤n) (z : J→ℝ) :
    sampledAffineReserveParamsDot r i j flip L n z =
      sampledReservePaddedParamsDot r i j flip (L.map (fun l => sampledAffineReserveLetter_eval_dot l z))
        n (by simpa only [List.length_map] using hn) := by
  funext a
  by_cases ha : a.val<L.length
  · have ha' : a.val<((L.map (fun l => sampledAffineReserveLetter_eval_dot l z)).map
        (sampledReserveLetterBlockDot r i j flip)).length := by simpa only [List.length_map] using ha
    simp only [sampledAffineReserveParamsDot,dite_eq_left ha,sampledReservePaddedParamsDot,
      sampledReservePaddedBlockListDot,List.getElem_append_left ha',List.getElem_map]
  · have ha' : ((L.map (fun l => sampledAffineReserveLetter_eval_dot l z)).map
        (sampledReserveLetterBlockDot r i j flip)).length≤a.val := by
      simpa only [List.length_map] using (Nat.le_of_not_gt ha)
    simp only [sampledAffineReserveParamsDot,dite_eq_right ha,sampledReservePaddedParamsDot,
      sampledReservePaddedBlockListDot,List.getElem_append_right ha',List.getElem_replicate]

theorem sampled_affine_reserve_params_axis_dot {J : Type*} [DecidableEq J]
    (r : ℝ) (i j : MaskIndex) (flip : Bool)
    (L : List (SampledAffineReserveLetterDot J)) (n : ℕ) (k : J) (t : ℝ) :
    sampledAffineReserveParamsDot r i j flip L n (t • (Pi.single k (1:ℝ) : J→ℝ)) =
      sampledAffineReserveParamsDot r i j flip L n 0 +
        t • sampledAffineReserveDirectionDot r i j flip L n k := by
  funext a
  by_cases ha : a.val<L.length
  · simp only [sampledAffineReserveParamsDot,sampledAffineReserveDirectionDot,dite_eq_left ha,
      Pi.add_apply,Pi.smul_apply]
    exact sampled_affine_letter_block_axis_dot r i j flip L[a.val] k t
  · simp [sampledAffineReserveParamsDot,sampledAffineReserveDirectionDot,ha]

theorem sampled_affine_reserve_direction_norm_dot {J : Type*} [DecidableEq J]
    (r : ℝ) (i j : MaskIndex) (flip : Bool)
    (L : List (SampledAffineReserveLetterDot J)) (n : ℕ) (k : J)
    (hSlope : ∀ l∈L, |sampledAffineLetterSlopeDot l k|≤1) :
    ‖sampledAffineReserveDirectionDot r i j flip L n k‖≤1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro a
  by_cases ha : a.val<L.length
  · simp only [sampledAffineReserveDirectionDot,dite_eq_left ha]
    exact sampled_affine_letter_block_direction_norm_dot r i j flip L[a.val] k
      (hSlope _ (List.getElem_mem _))
  · simp [sampledAffineReserveDirectionDot,ha]

theorem sampled_affine_reserve_base_norm_dot {J : Type*}
    (r : ℝ) (i j : MaskIndex) (flip : Bool)
    (L : List (SampledAffineReserveLetterDot J)) (n : ℕ)
    {R : ℝ} (hR : 0≤R) (hBase : ∀ l∈L, |l.base|≤R) :
    ‖sampledAffineReserveParamsDot r i j flip L n 0‖≤R := by
  apply (pi_norm_le_iff_of_nonneg hR).mpr
  intro a
  by_cases ha : a.val<L.length
  · simp only [sampledAffineReserveParamsDot,dite_eq_left ha]
    apply sampled_reserve_letter_block_norm_dot r i j flip _ hR
    have he : (sampledAffineReserveLetter_eval_dot L[a.val] 0).arg=L[a.val].base := by
      cases h : L[a.val].active <;> simp [sampledAffineReserveLetter_eval_dot,h]
    rw [he]
    exact hBase _ (List.getElem_mem _)
  · simpa [sampledAffineReserveParamsDot,ha] using hR

/-- All original literal sample times lie in the common sample mesh
radius; the one possible active slope is exactly a sample time. -/
theorem sampled_pure_axis_time_bound_dot {N : ℕ} (h : ℝ) (hh : 0≤h)
    (k : PureAxisSampleDot N) : |sampledPureAxisTimeDot h k|≤h*((N+1 : ℕ):ℝ) := by
  have ht : 0≤sampledPureAxisTimeDot h k := by dsimp [sampledPureAxisTimeDot]; positivity
  have hk : (k.2.val:ℝ)≤((N+1 : ℕ):ℝ) := by exact_mod_cast (Nat.le_of_lt k.2.isLt)
  rw [abs_of_nonneg ht,sampledPureAxisTimeDot]
  exact mul_le_mul_of_nonneg_left hk hh

theorem sampled_column_literal_base_slope_bound_dot {d N : ℕ}
    (h : ℝ) (hh : 0≤h) (col : PureAxisColumnDot d N)
    (l : SampledAffineReserveLetterDot (PureAxisColumnDot d N))
    (hl : l∈sampledColumnLiteralLettersDot h col) :
    |l.base|≤h*((N+1 : ℕ):ℝ) ∧
      ∀ k, |sampledAffineLetterSlopeDot l k|≤h*((N+1 : ℕ):ℝ) := by
  have h0 : 0≤h*((N+1 : ℕ):ℝ) := by positivity
  have hFixed (inverse : Bool) (j : PureAxisSampleDot N) :
      |(sampledFixedLetterDot (J:=PureAxisColumnDot d N) h inverse j).base|≤h*((N+1 : ℕ):ℝ) ∧
        ∀ k : PureAxisColumnDot d N, |sampledAffineLetterSlopeDot (sampledFixedLetterDot h inverse j) k|≤h*((N+1 : ℕ):ℝ) := by
    refine ⟨sampled_pure_axis_time_bound_dot h hh j,?_⟩
    intro k
    simpa [sampledFixedLetterDot,sampledAffineLetterSlopeDot] using h0
  have hActive : |(sampledActiveLetterDot h col).base|≤h*((N+1 : ℕ):ℝ) ∧
      ∀ k, |sampledAffineLetterSlopeDot (sampledActiveLetterDot h col) k|≤h*((N+1 : ℕ):ℝ) := by
    refine ⟨sampled_pure_axis_time_bound_dot h hh col.2,?_⟩
    intro k
    by_cases hk : col=k
    · simpa [sampledActiveLetterDot,sampledAffineLetterSlopeDot,hk] using
        sampled_pure_axis_time_bound_dot h hh col.2
    · simpa [sampledActiveLetterDot,sampledAffineLetterSlopeDot,hk] using h0
  simp only [sampledColumnLiteralLettersDot, List.append_assoc] at hl
  change l∈((List.ofFn col.1.2).map (sampledFixedLetterDot h true) ++
    ([sampledFixedLetterDot h true col.2,sampledActiveLetterDot h col] ++
      (List.ofFn col.1.2).reverse.map (sampledFixedLetterDot h false))) at hl
  rcases List.mem_append.mp hl with hp|hrest
  · obtain ⟨k,_,rfl⟩ := List.mem_map.mp hp
    exact hFixed true k
  · rcases List.mem_append.mp hrest with hm|hr
    · rcases List.mem_cons.mp hm with hfirst|hsecond
      · rw [hfirst]
        exact hFixed true col.2
      · have ha : l=sampledActiveLetterDot h col := List.mem_singleton.mp hsecond
        rw [ha]
        exact hActive
    · obtain ⟨k,_,rfl⟩ := List.mem_map.mp hr
      exact hFixed false k

theorem sampled_common_literal_base_slope_bound_dot {d N : ℕ}
    (h : ℝ) (hh : 0≤h) (l : SampledAffineReserveLetterDot (PureAxisColumnDot d N))
    (hl : l∈sampledCommonLiteralLettersDot h) :
    |l.base|≤h*((N+1 : ℕ):ℝ) ∧
      ∀ k, |sampledAffineLetterSlopeDot l k|≤h*((N+1 : ℕ):ℝ) := by
  obtain ⟨col,_,hcol⟩ := List.mem_flatMap.mp hl
  exact sampled_column_literal_base_slope_bound_dot h hh col l hcol

def sampledCommonReserveDirectionDot {d N : ℕ} (h r : ℝ) (i j : MaskIndex) (flip : Bool)
    (k : PureAxisColumnDot d N) :
    Fin (sampledCommonReserveCountDot (d:=d) (N:=N) h)→GeneralStreetBlockParamDot :=
  sampledAffineReserveDirectionDot r i j flip (sampledCommonLiteralLettersDot h)
    (sampledCommonReserveCountDot h) k

theorem sampled_common_reserve_params_eq_affine_dot {d N : ℕ}
    (h r : ℝ) (i j : MaskIndex) (flip : Bool) (z : PureAxisColumnDot d N→ℝ) :
    sampledCommonReserveParamsDot h r i j flip z =
      sampledAffineReserveParamsDot r i j flip (sampledCommonLiteralLettersDot h)
        (sampledCommonReserveCountDot h) z := by
  symm
  exact sampled_affine_reserve_params_eq_padded_dot r i j flip (sampledCommonLiteralLettersDot h)
    (sampledCommonReserveCountDot h) (sampled_reserve_pow2_minus_one_large_dot _) z

theorem sampled_common_reserve_axis_dot {d N : ℕ} (h r : ℝ) (i j : MaskIndex) (flip : Bool)
    (k : PureAxisColumnDot d N) (t : ℝ) :
    sampledCommonReserveParamsDot h r i j flip (t • (Pi.single k (1:ℝ) : PureAxisColumnDot d N→ℝ)) =
      sampledCommonReserveParamsDot h r i j flip 0+t•sampledCommonReserveDirectionDot h r i j flip k := by
  rw [sampled_common_reserve_params_eq_affine_dot,sampled_common_reserve_params_eq_affine_dot]
  exact sampled_affine_reserve_params_axis_dot r i j flip (sampledCommonLiteralLettersDot h)
    (sampledCommonReserveCountDot h) k t

theorem sampled_common_reserve_direction_norm_dot {d N : ℕ}
    (h r : ℝ) (i j : MaskIndex) (flip : Bool)
    (hh : 0≤h) (hOne : h*((N+1 : ℕ):ℝ)≤1) (k : PureAxisColumnDot d N) :
    ‖sampledCommonReserveDirectionDot h r i j flip k‖≤1 := by
  apply sampled_affine_reserve_direction_norm_dot
  intro l hl
  exact ((sampled_common_literal_base_slope_bound_dot h hh l hl).2 k).trans hOne

theorem sampled_common_reserve_base_norm_dot {d N : ℕ}
    (h r : ℝ) (i j : MaskIndex) (flip : Bool) (hh : 0≤h) :
    ‖sampledCommonReserveParamsDot (d:=d) (N:=N) h r i j flip 0‖≤h*((N+1 : ℕ):ℝ) := by
  rw [sampled_common_reserve_params_eq_affine_dot]
  apply sampled_affine_reserve_base_norm_dot _ _ _ _ _ _ (by positivity)
  intro l hl
  exact (sampled_common_literal_base_slope_bound_dot h hh l hl).1

/-- Actual reserved parameter directional derivative transfer. The
right logarithm at the exhibited sample point is the literal derivative
because the actual common word is identity there. The fixed directions
are the original affine letter slopes, not reparametrized unbounded
coordinate directions. -/
theorem sampled_common_reserve_actual_derivative_dot {d N : ℕ} {R : Type*}
    [NormedRing R] [NormedAlgebra ℝ R]
    (h r : ℝ) (i j : MaskIndex) (flip : Bool)
    (F : (Fin (sampledCommonReserveCountDot (d:=d) (N:=N) h)→GeneralStreetBlockParamDot)→R)
    (W : (PureAxisColumnDot d N→ℝ)→R)
    (hEq : ∀ z, F (sampledCommonReserveParamsDot h r i j flip z)=W z)
    (hDiffF : DifferentiableAt ℝ F (sampledCommonReserveParamsDot h r i j flip 0))
    (hDiffW : DifferentiableAt ℝ W 0) (hW₀ : W 0=1) :
    F (sampledCommonReserveParamsDot h r i j flip 0)=1 ∧
      ∀ k : PureAxisColumnDot d N,
        fderiv ℝ F (sampledCommonReserveParamsDot h r i j flip 0)
          (sampledCommonReserveDirectionDot h r i j flip k) =
        fderiv ℝ W 0 (Pi.single k (1:ℝ) : PureAxisColumnDot d N→ℝ) := by
  refine ⟨(hEq 0).trans hW₀,?_⟩
  intro k
  let b := sampledCommonReserveParamsDot (d:=d) (N:=N) h r i j flip 0
  let v := sampledCommonReserveDirectionDot h r i j flip k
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
    change F (sampledCommonReserveParamsDot h r i j flip 0+
      t•sampledCommonReserveDirectionDot h r i j flip k)=
        W (t • (Pi.single k (1:ℝ) : PureAxisColumnDot d N→ℝ))
    rw [←sampled_common_reserve_axis_dot h r i j flip k t,hEq]
  rw [hLineEq] at hFLine
  exact hFLine.deriv.symm.trans hWLine.deriv

#print axioms sampled_affine_letter_axis_arg_dot
#print axioms sampled_physical_axis_add_smul_dot
#print axioms sampled_physical_axis_norm_dot
#print axioms sampled_affine_letter_block_axis_dot
#print axioms sampled_affine_letter_block_direction_norm_dot
#print axioms sampled_reserve_letter_block_norm_dot
#print axioms sampled_affine_reserve_params_eq_padded_dot
#print axioms sampled_affine_reserve_params_axis_dot
#print axioms sampled_affine_reserve_direction_norm_dot
#print axioms sampled_affine_reserve_base_norm_dot
#print axioms sampled_pure_axis_time_bound_dot
#print axioms sampled_column_literal_base_slope_bound_dot
#print axioms sampled_common_literal_base_slope_bound_dot
#print axioms sampled_common_reserve_params_eq_affine_dot
#print axioms sampled_common_reserve_axis_dot
#print axioms sampled_common_reserve_direction_norm_dot
#print axioms sampled_common_reserve_base_norm_dot
#print axioms sampled_common_reserve_actual_derivative_dot

end Wigner.SupplementPV
