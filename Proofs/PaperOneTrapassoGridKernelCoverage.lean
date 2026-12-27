module
public import PaperOneTrapassoGridLongAssembly
public import PaperOneTrapassoPhysicalNearPair
public import Mathlib.Algebra.Order.Archimedean.Basic

@[expose] public section

/-!
# Complete finite near/long pointwise coverage on compact tests

Every compact midpoint lies in exactly one original stopped cell.
An actual separation at least that cell width lies in exactly one
half-open dyadic band; compact support bounds the required band
indices uniformly over the finite cell family. Negative separation
is the actual transposed conjugate positive kernel. Thus no
infinite series or conditional integral is used in passing from
the computed finite operators to the physical truncated kernel.

-/
noncomputable section
namespace Wigner.PaperOneTrapasso
open Set Filter MeasureTheory
open scoped BigOperators ComplexConjugate
attribute [local instance] Classical.propDecidable

/-- Uniform finite separation cutoff on any finite positive-width
family, independently of ε. -/
theorem finite_dyadic_band_upper_dot (I : Finset ℤ) (T : ℝ) :
    ∃ M : ℕ,∀ k∈I,T<(2:ℝ)^M*dyadicScaleDot k := by
  induction I using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert k I hk IH =>
    obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (T/dyadicScaleDot k) (by norm_num : (1:ℝ)<2)
    obtain ⟨n,hn⟩ := IH
    refine ⟨max m n,?_⟩
    intro l hl
    have hs := dyadicScale_pos_dot l
    rcases Finset.mem_insert.mp hl with rfl|hl
    · exact ((div_lt_iff₀ hs).mp hm).trans_le
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (le_max_left m n)) hs.le)
    · exact (hn l hl).trans_le
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (le_max_right m n)) hs.le)

theorem dyadic_band_exists_dot {s t : ℝ} (hs : 0<s) (ht : s≤t)
    {M : ℕ} (hM : t<(2:ℝ)^M*s) :
    ∃ n∈Finset.range M,t∈Ico ((2:ℝ)^n*s) (2*((2:ℝ)^n*s)) := by
  have hr : 1≤t/s := (le_div_iff₀ hs).2 (by simpa using ht)
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near hr (by norm_num : (1:ℝ)<2)
  have hlow := (le_div_iff₀ hs).mp hn
  have hhigh : t<2*((2:ℝ)^n*s) := by
    have h := (div_lt_iff₀ hs).mp hn'
    rw [pow_succ] at h
    calc
      _ < (2:ℝ)^n*2*s := h
      _ = _ := by ring
  have hnM : n<M := by
    by_contra h
    have hle : (2:ℝ)^M*s≤(2:ℝ)^n*s :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (le_of_not_gt h)) hs.le
    linarith
  exact ⟨n,Finset.mem_range.mpr hnM,hlow,hhigh⟩

theorem dyadic_band_unique_dot {s t : ℝ} (hs : 0<s) {n m : ℕ}
    (hn : t∈Ico ((2:ℝ)^n*s) (2*((2:ℝ)^n*s)))
    (hm : t∈Ico ((2:ℝ)^m*s) (2*((2:ℝ)^m*s))) : n=m := by
  have hOrder (i j : ℕ) (hij : i<j) :
      2*((2:ℝ)^i*s)≤(2:ℝ)^j*s := by
    calc
      _ = (2:ℝ)^(i+1)*s := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (Nat.succ_le_of_lt hij)) hs.le
  rcases lt_trichotomy n m with h|h|h
  · exact False.elim (not_lt_of_ge ((hOrder n m h).trans hm.1) hn.2)
  · exact h
  · exact False.elim (not_lt_of_ge ((hOrder m n h).trans hn.1) hm.2)

/-- The actual full kernel is selfadjoint under interchange of the
two integration variables, both on the omitted band and off it. -/
theorem physicalGraph_swap_conj_dot (f : ℝ→ℝ) (ε x y : ℝ) :
    conj (physicalGraphKernelDot f ε y x)=physicalGraphKernelDot f ε x y := by
  have hAbs : |y-x|=|x-y| := by rw [← abs_neg (x-y),neg_sub]
  have hMid : (y+x)/2=(x+y)/2 := by ring
  unfold physicalGraphKernelDot
  rw [hAbs,hMid]
  by_cases h : ε < |x-y|
  · rw [ite_eq_left h,ite_eq_left h]
    simp only [map_div₀,← Complex.exp_conj,map_mul,map_ofNat,Complex.conj_ofReal,Complex.conj_I]
    congr 1
    · congr 1
      push_cast
      ring
    · push_cast
      ring
  · simp [h]

theorem positiveLongCell_as_physical_dot (γ : ℝ→ℝ) (a b R ε x y : ℝ) (hR : 0<R)
    (_hε : 0<ε) :
    positiveLongCellKernelDot γ a b R ε x y=
      if (x+y)/2∈Ico a b ∧ x-y∈Ico R (2*R) then
        physicalGraphKernelDot (fun m=>2*Real.pi*γ m) ε x y else 0 := by
  unfold positiveLongCellKernelDot
  by_cases h : (x+y)/2∈Ico a b ∧ x-y∈Ico R (2*R)
  · have ht : 0<x-y := hR.trans_le h.2.1
    rw [ite_eq_left h]
    unfold physicalGraphKernelDot
    rw [abs_of_pos ht]
    by_cases hcut : ε<x-y
    · rw [ite_eq_left ⟨h.1,h.2,hcut⟩,ite_eq_left hcut]
      congr 1
      congr 1
      push_cast
      ring
    · rw [ite_eq_right (fun H=>hcut H.2.2),ite_eq_right hcut]
  · rw [ite_eq_right (fun H=>h ⟨H.1,H.2.1⟩),ite_eq_right h]

/-- Exact literal midpoint restriction in the finite positive
double-scale sum, reduced to the selected original cell and all
selected dyadic separations. -/
theorem gridPositiveLong_selected_dot (S : Finset (ℤ×ℤ)) (J : Finset ℕ)
    (γ : ℝ→ℝ) (hγ : Continuous γ) (ε : ℝ)
    (hD : (↑S : Set (ℤ×ℤ)).PairwiseDisjoint (fun p=>gridCellDot p.1 p.2))
    (z : ℝ×ℝ) {p : ℤ×ℤ} (hp : p∈S)
    (hm : (z.1+z.2)/2∈gridCellDot p.1 p.2) :
    (gridPositiveLongDataDot S J γ hγ ε).K z=
      ∑ n∈J,positiveLongCellKernelDot γ (gridCellLeftDot p.1 p.2)
        (gridCellRightDot p.1 p.2) ((2:ℝ)^n*dyadicScaleDot p.1) ε z.1 z.2 := by
  have hpK : p.1∈gridFamilyScalesDot S := Finset.mem_image.mpr ⟨p,hp,rfl⟩
  have hpJ := (gridFamilyAtScale_mem_dot S p.1 p.2).mpr hp
  change (∑ n∈J,∑ k∈gridFamilyScalesDot S,∑ j∈gridFamilyAtScaleDot S k,
    positiveLongCellKernelDot γ (gridFamilyStartDot k j) (gridFamilyStartDot k j+dyadicScaleDot k)
      ((2:ℝ)^n*dyadicScaleDot k) ε z.1 z.2)=_
  refine Finset.sum_congr rfl fun n _=>?_
  have hZero (k j : ℤ) (hj : j∈gridFamilyAtScaleDot S k) (hne : (k,j)≠p) :
      positiveLongCellKernelDot γ (gridFamilyStartDot k j) (gridFamilyStartDot k j+dyadicScaleDot k)
        ((2:ℝ)^n*dyadicScaleDot k) ε z.1 z.2=0 := by
    by_contra hn
    have hx := (positiveLongCell_nonzero_filter_dot γ (gridFamilyStartDot k j)
      (gridFamilyStartDot k j+dyadicScaleDot k) ((2:ℝ)^n*dyadicScaleDot k) ε z.1 z.2 hn).1
    unfold dyadicScaleDot at hx
    rw [gridFamilyStart_right_dot] at hx
    exact Set.disjoint_left.mp (hD ((gridFamilyAtScale_mem_dot S k j).mp hj) hp hne) hx hm
  rw [Finset.sum_eq_single_of_mem p.1 hpK]
  · rw [Finset.sum_eq_single_of_mem p.2 hpJ]
    · unfold dyadicScaleDot
      rw [gridFamilyStart_right_dot]
      rfl
    · intro j hj hne
      exact hZero p.1 j hj (fun h=>hne (congrArg Prod.snd h))
  · intro k _ hne
    exact Finset.sum_eq_zero fun j hj=>hZero k j hj (fun h=>hne (congrArg Prod.fst h))

/-- For a compact separation, the exact finite positive long sum
is the original physical kernel when positive separation reaches
the selected cell width, and zero otherwise. -/
theorem gridPositiveLong_eq_physical_dot (S : Finset (ℤ×ℤ)) (M : ℕ)
    (γ : ℝ→ℝ) (hγ : Continuous γ) {ε : ℝ} (hε : 0<ε)
    (hD : (↑S : Set (ℤ×ℤ)).PairwiseDisjoint (fun p=>gridCellDot p.1 p.2))
    (z : ℝ×ℝ) {p : ℤ×ℤ} (hp : p∈S)
    (hm : (z.1+z.2)/2∈gridCellDot p.1 p.2)
    (hM : z.1-z.2<(2:ℝ)^M*dyadicScaleDot p.1) :
    (gridPositiveLongDataDot S (Finset.range M) γ hγ ε).K z=
      if dyadicScaleDot p.1≤z.1-z.2 then
        physicalGraphKernelDot (fun m=>2*Real.pi*γ m) ε z.1 z.2 else 0 := by
  rw [gridPositiveLong_selected_dot S _ γ hγ ε hD z hp hm]
  let s := dyadicScaleDot p.1
  have hs : 0<s := dyadicScale_pos_dot p.1
  by_cases hLong : s≤z.1-z.2
  · obtain ⟨n,hn,hBand⟩ := dyadic_band_exists_dot hs hLong hM
    rw [ite_eq_left hLong,Finset.sum_eq_single_of_mem n hn]
    · rw [positiveLongCell_as_physical_dot γ _ _ _ ε z.1 z.2 (mul_pos (by positivity) hs) hε,
        ite_eq_left ⟨hm,hBand⟩]
    · intro m _ hne
      rw [positiveLongCell_as_physical_dot γ _ _ _ ε z.1 z.2 (mul_pos (by positivity) hs) hε]
      exact ite_eq_right (fun H=>hne (dyadic_band_unique_dot hs H.2 hBand))
  · rw [ite_eq_right hLong]
    apply Finset.sum_eq_zero
    intro n _
    rw [positiveLongCell_as_physical_dot γ _ _ _ ε z.1 z.2 (mul_pos (by positivity) hs) hε]
    apply ite_eq_right
    intro H
    have hpow : (1:ℝ)≤2^n := one_le_pow₀ (by norm_num)
    exact hLong ((by simpa using mul_le_mul_of_nonneg_right hpow hs.le : s≤(2:ℝ)^n*s).trans H.2.1)

/-- The actual near term at a selected cell. -/
theorem gridPhysicalNear_selected_dot (S : Finset (ℤ×ℤ)) (γ : ℝ→ℝ) (ε : ℝ)
    (hD : (↑S : Set (ℤ×ℤ)).PairwiseDisjoint (fun p=>gridCellDot p.1 p.2))
    (z : ℝ×ℝ) {p : ℤ×ℤ} (hp : p∈S)
    (hm : (z.1+z.2)/2∈gridCellDot p.1 p.2) :
    finitePhysicalNearKernelDot S (fun i=>gridCellLeftDot i.1 i.2)
      (fun i=>gridCellRightDot i.1 i.2) γ ε z=
      if |z.1-z.2|<dyadicScaleDot p.1 then
        physicalGraphKernelDot (fun m=>2*Real.pi*γ m) ε z.1 z.2 else 0 := by
  unfold finitePhysicalNearKernelDot
  rw [Finset.sum_eq_single_of_mem p hp]
  · have hm' : (z.1+z.2)/2∈Ico (gridCellLeftDot p.1 p.2) (gridCellRightDot p.1 p.2) := hm
    simp only [gridCell_length_dot,hm',true_and,dyadicScaleDot]
    congr 1 <;> first | exact Subsingleton.elim _ _ | rfl
  · intro q hq hne
    exact ite_eq_right fun h=>Set.disjoint_left.mp (hD hq hp hne) h.1 hm

/-- Actual literal near + positive long + adjoint long decomposition,
including the exact equality case at a cell width. -/
theorem gridGraphKernel_decompose_dot (S : Finset (ℤ×ℤ)) (M : ℕ)
    (γ : ℝ→ℝ) (hγ : Continuous γ) {ε : ℝ} (hε : 0<ε)
    (hD : (↑S : Set (ℤ×ℤ)).PairwiseDisjoint (fun p=>gridCellDot p.1 p.2))
    (z : ℝ×ℝ) {p : ℤ×ℤ} (hp : p∈S)
    (hm : (z.1+z.2)/2∈gridCellDot p.1 p.2)
    (hM : |z.1-z.2|<(2:ℝ)^M*dyadicScaleDot p.1) :
    physicalGraphKernelDot (fun m=>2*Real.pi*γ m) ε z.1 z.2=
      finitePhysicalNearKernelDot S (fun i=>gridCellLeftDot i.1 i.2)
        (fun i=>gridCellRightDot i.1 i.2) γ ε z+
      (gridPositiveLongDataDot S (Finset.range M) γ hγ ε).K z+
      (finiteKernelAdjointDataDot (gridPositiveLongDataDot S (Finset.range M) γ hγ ε)).K z := by
  have hs := dyadicScale_pos_dot p.1
  have hm' : (z.2+z.1)/2∈gridCellDot p.1 p.2 := by rwa [add_comm z.2 z.1]
  have hP := gridPositiveLong_eq_physical_dot S M γ hγ hε hD z hp hm ((le_abs_self _).trans_lt hM)
  have hN := gridPositiveLong_eq_physical_dot S M γ hγ hε hD z.swap hp hm'
    (show z.2-z.1<(2:ℝ)^M*dyadicScaleDot p.1 by linarith [neg_abs_le (z.1-z.2)])
  rw [gridPhysicalNear_selected_dot S γ ε hD z hp hm,hP]
  change _ = _ + _ + conj ((gridPositiveLongDataDot S (Finset.range M) γ hγ ε).K z.swap)
  rw [hN]
  simp only [Prod.swap]
  by_cases ht : 0≤z.1-z.2
  · have hn : ¬dyadicScaleDot p.1≤z.2-z.1 := by linarith
    rw [abs_of_nonneg ht,ite_eq_right hn,map_zero,add_zero]
    by_cases h : z.1-z.2<dyadicScaleDot p.1
    · simp [h,not_le_of_gt h]
    · simp [h,le_of_not_gt h]
  · have hp' : ¬dyadicScaleDot p.1≤z.1-z.2 := by linarith
    rw [abs_of_neg (lt_of_not_ge ht),ite_eq_right hp',add_zero]
    by_cases h : z.2-z.1<dyadicScaleDot p.1
    · have h' : -(z.1-z.2)<dyadicScaleDot p.1 := by linarith
      simp [h,h',not_le_of_gt h]
    · have h' : ¬ -(z.1-z.2)<dyadicScaleDot p.1 := by linarith
      rw [ite_eq_right h',ite_eq_left (le_of_not_gt h),zero_add,physicalGraph_swap_conj_dot]

#print axioms finite_dyadic_band_upper_dot
#print axioms dyadic_band_exists_dot
#print axioms dyadic_band_unique_dot
#print axioms physicalGraph_swap_conj_dot
#print axioms positiveLongCell_as_physical_dot
#print axioms gridPositiveLong_selected_dot
#print axioms gridPositiveLong_eq_physical_dot
#print axioms gridPhysicalNear_selected_dot
#print axioms gridGraphKernel_decompose_dot
end Wigner.PaperOneTrapasso
