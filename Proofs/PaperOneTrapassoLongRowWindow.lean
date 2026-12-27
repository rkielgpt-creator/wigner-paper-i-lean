module
public import PaperOneTrapassoCompositionAbsolute
public import PaperOneTrapassoGapPacking

@[expose] public section

/-!
# Actual long-cell row window and finite scale packing

The literal oscillatory pair kernel is zero unless its real
interaction set is nonempty. This forces the two physical output
windows and the difference of midpoints into the actual intervals.
Their intersection gives the geometric-mean row support length
bound. Equal-length finite disjoint cells then give at most 3N
active large cells at a fixed x, and at most 5Ns/t nearby small
cells for each large one. These estimates use literal interval
packing, not a separate abstract sparsity assumption.
-/
noncomputable section
namespace Wigner.PaperOneTrapasso
open Set MeasureTheory
open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable

def longPairOutputWindowDot (a b c d r x : ℝ) : Set ℝ :=
  Icc (c+r/2) (d+r) ∩ Icc (x-2*(b-c)) (x-2*(a-d))

theorem longPairKernel_nonzero_domain_dot (γ : ℝ→ℝ)
    (a b c d N ε x z : ℝ)
    (hn : pairLongKernelDot γ a b c d N ε x z≠0) :
    ∃ y,y∈pairLongDomainDot a b c d (N*(b-a)) (N*(d-c)) ε x z := by
  by_contra h
  have hEmpty : pairLongDomainDot a b c d (N*(b-a)) (N*(d-c)) ε x z=∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun y hy => h ⟨y,hy⟩
  exact hn (by simp [pairLongKernelDot,hEmpty])

theorem longPairKernel_nonzero_support_dot (γ : ℝ→ℝ)
    {a b c d N ε x z : ℝ} (_hI : 0<N*(b-a)) (hJ : 0<N*(d-c))
    (hts : N*(d-c)≤N*(b-a))
    (hn : pairLongKernelDot γ a b c d N ε x z≠0) :
    x∈Icc (a+N*(b-a)/2) (b+N*(b-a)) ∧
    z∈longPairOutputWindowDot a b c d (N*(d-c)) x ∧
    (a-N*(b-a)-(d-c)≤c ∧ c≤b+N*(b-a)) := by
  obtain ⟨y,hy⟩ := longPairKernel_nonzero_domain_dot γ a b c d N ε x z hn
  obtain ⟨hx,hz,hdiff,habs⟩ := pairLongDomain_support_dot hJ hts hy
  refine ⟨hx,⟨hz,⟨by linarith [hdiff.2],by linarith [hdiff.1]⟩⟩,?_⟩
  have hdist := abs_le.mp habs
  exact ⟨by linarith [hdiff.1,hdist.2],by linarith [hdiff.2,hdist.1]⟩

theorem longPairOutputWindow_measurable_dot (a b c d r x : ℝ) :
    MeasurableSet (longPairOutputWindowDot a b c d r x) :=
  measurableSet_Icc.inter measurableSet_Icc

theorem longPairOutputWindow_finite_dot (a b c d r x : ℝ) :
    (volume : Measure ℝ) (longPairOutputWindowDot a b c d r x)≠∞ :=
  ne_of_lt ((measure_mono Set.inter_subset_left).trans_lt measure_Icc_lt_top)

theorem longPairOutputWindow_length_dot {a b c d N x : ℝ}
    (hab : a<b) (hcd : c<d) (hts : d-c≤b-a) (hN : 1≤N) :
    (volume : Measure ℝ).real (longPairOutputWindowDot a b c d (N*(d-c)) x)≤
      3*Real.sqrt ((N*(d-c))*(b-a)) := by
  let s := b-a
  let t := d-c
  let r := N*t
  let A := longPairOutputWindowDot a b c d r x
  have hs : 0<s := sub_pos.mpr hab
  have ht : 0<t := sub_pos.mpr hcd
  have hr : 0<r := mul_pos (by linarith) ht
  have htr : t≤r := by
    change t≤N*t
    calc
      t = 1*t := (one_mul t).symm
      _ ≤ N*t := mul_le_mul_of_nonneg_right hN ht.le
  have h1 : volume.real A≤2*r := by
    have h := measureReal_mono (μ:=(volume : Measure ℝ))
      (Set.inter_subset_left : A⊆Icc (c+r/2) (d+r))
      (ne_of_lt measure_Icc_lt_top)
    rw [Real.volume_real_Icc_of_le (by linarith : c+r/2≤d+r)] at h
    change volume.real A ≤ d + r - (c + r/2) at h
    linarith [h,show d-c≤r from htr]
  have h2 : volume.real A≤4*s := by
    have h := measureReal_mono (μ:=(volume : Measure ℝ))
      (Set.inter_subset_right : A⊆Icc (x-2*(b-c)) (x-2*(a-d)))
      (ne_of_lt measure_Icc_lt_top)
    rw [Real.volume_real_Icc_of_le (by linarith : x-2*(b-c)≤x-2*(a-d))] at h
    change volume.real A ≤ x - 2 * (a - d) - (x - 2 * (b - c)) at h
    dsimp [s]
    linarith [h,show d-c≤b-a from hts]
  have h0 : 0≤volume.real A := measureReal_nonneg
  have hP : (volume.real A)^2≤(2*r)*(4*s) := by
    rw [pow_two]
    exact mul_le_mul h1 h2 h0 (by positivity)
  have hQ : volume.real A≤Real.sqrt (9*(r*s)) :=
    (Real.le_sqrt h0 (by positivity)).2 (by nlinarith [hP])
  rw [Real.sqrt_mul (show (0:ℝ)≤9 by norm_num),show Real.sqrt (9:ℝ)=3 by rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num : (0:ℝ)<3)]; norm_num] at hQ
  exact hQ

/-- Integration of the literal pointwise pair estimate uses its
actual finite output window, not the whole ambient line. -/
theorem longPairKernel_row_of_pointwise_dot (γ : ℝ→ℝ) (hγ : Continuous γ)
    {a b c d N ε x B : ℝ}
    (hab : a<b) (hcd : c<d) (hts : d-c≤b-a) (hN : 1≤N) (hε : 0<ε)
    (hB : 0≤B) (hPoint : ∀ z,‖pairLongKernelDot γ a b c d N ε x z‖≤B) :
    (∫ z,‖pairLongKernelDot γ a b c d N ε x z‖)≤
      B*(3*Real.sqrt ((N*(d-c))*(b-a))) := by
  have hI : 0<N*(b-a) := mul_pos (by linarith) (sub_pos.mpr hab)
  have hJ : 0<N*(d-c) := mul_pos (by linarith) (sub_pos.mpr hcd)
  have hOrder : N*(d-c)≤N*(b-a) := mul_le_mul_of_nonneg_left hts (by linarith)
  let A := longPairOutputWindowDot a b c d (N*(d-c)) x
  have hA : MeasurableSet A := longPairOutputWindow_measurable_dot a b c d (N*(d-c)) x
  have hFin : (volume : Measure ℝ) A≠∞ := longPairOutputWindow_finite_dot a b c d (N*(d-c)) x
  have hMajor : Integrable (A.indicator (fun _ : ℝ => B)) :=
    (integrable_indicator_iff hA).2 (integrableOn_const hFin)
  let D := positiveLongCellProductDataDot γ hγ a b c d N ε hI hJ
  have hf : (fun z=>‖D.K (x,z)‖)=(fun z=>‖pairLongKernelDot γ a b c d N ε x z‖) := by
    funext z
    exact congrArg norm (positiveLongCellProduct_value_dot γ hγ a b c d N ε x z hI hJ hε)
  have hInt : Integrable (fun z=>‖pairLongKernelDot γ a b c d N ε x z‖) :=
    hf ▸ (finiteKernel_row_bound_dot D x).1
  have hp (z : ℝ) : ‖pairLongKernelDot γ a b c d N ε x z‖≤A.indicator (fun _ : ℝ=>B) z := by
    by_cases hz : z∈A
    · rw [Set.indicator_of_mem hz]
      exact hPoint z
    · have hZero : pairLongKernelDot γ a b c d N ε x z=0 := by
        by_contra hn
        exact hz (longPairKernel_nonzero_support_dot γ hI hJ hOrder hn).2.1
      rw [hZero,norm_zero,Set.indicator_of_notMem hz]
  calc
    _ ≤ ∫ z,A.indicator (fun _ : ℝ=>B) z := integral_mono hInt hMajor hp
    _ = volume.real A*B := by
      rw [integral_indicator hA,integral_const,smul_eq_mul,measureReal_restrict_apply_univ]
    _ ≤ (3*Real.sqrt ((N*(d-c))*(b-a)))*B :=
      mul_le_mul_of_nonneg_right (longPairOutputWindow_length_dot hab hcd hts hN) hB
    _ = _ := mul_comm _ _

def activeLongCellsDot {ι : Type*} (S : Finset ι) (a : ι→ℝ) (s N x : ℝ) : Finset ι :=
  S.filter (fun i=>x∈Icc (a i+N*s/2) (a i+s+N*s))

def nearLongSmallCellsDot {κ : Type*} (T : Finset κ) (c : κ→ℝ) (a s t N : ℝ) : Finset κ :=
  T.filter (fun j=>a-N*s-t≤c j ∧ c j≤a+s+N*s)

theorem activeLongCells_count_dot {ι : Type*} (S : Finset ι) (a : ι→ℝ)
    {s N x : ℝ} (hs : 0<s) (hN : 1≤N)
    (hDisj : (↑S : Set ι).PairwiseDisjoint (fun i=>Ico (a i) (a i+s))) :
    ((activeLongCellsDot S a s N x).card:ℝ)≤3*N := by
  let A := activeLongCellsDot S a s N x
  have hSub : ∀ i∈A,i∈S := fun i hi=>(Finset.mem_filter.mp hi).1
  have hD : (↑A : Set ι).PairwiseDisjoint (fun i=>Ico (a i) (a i+s)) :=
    fun i hi j hj hne=>hDisj (hSub i hi) (hSub j hj) hne
  have hNs : s≤N*s := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hN hs.le
  have h := equal_cell_count_real_dot A a hs
    (A:=x-s-N*s) (B:=x-N*s/2) (by linarith) hD
    (fun i hi=>by
      have hh := (Finset.mem_filter.mp hi).2
      exact ⟨by linarith [hh.2],by linarith [hh.1]⟩)
  have hh : (A.card:ℝ)*s≤(3*N)*s := by nlinarith [h,hNs]
  exact le_of_mul_le_mul_right hh hs

theorem nearLongSmallCells_count_dot {κ : Type*} (T : Finset κ) (c : κ→ℝ)
    {a s t N : ℝ} (hs : 0<s) (ht : 0<t) (hts : t≤s) (hN : 1≤N)
    (hDisj : (↑T : Set κ).PairwiseDisjoint (fun i=>Ico (c i) (c i+t))) :
    ((nearLongSmallCellsDot T c a s t N).card:ℝ)≤5*N*(s/t) := by
  let A := nearLongSmallCellsDot T c a s t N
  have hSub : ∀ i∈A,i∈T := fun i hi=>(Finset.mem_filter.mp hi).1
  have hD : (↑A : Set κ).PairwiseDisjoint (fun i=>Ico (c i) (c i+t)) :=
    fun i hi j hj hne=>hDisj (hSub i hi) (hSub j hj) hne
  have hNs : s≤N*s := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hN hs.le
  have h := equal_cell_count_real_dot A c ht
    (A:=a-N*s-t) (B:=a+s+N*s) (by linarith) hD
    (fun i hi=>(Finset.mem_filter.mp hi).2)
  have hh : (A.card:ℝ)*t≤5*N*s := by nlinarith [h,hNs,hts]
  have hv := (le_div_iff₀ ht).2 hh
  calc
    (A.card:ℝ)≤5*N*s/t := hv
    _=5*N*(s/t) := by ring

#print axioms longPairKernel_nonzero_domain_dot
#print axioms longPairKernel_nonzero_support_dot
#print axioms longPairOutputWindow_measurable_dot
#print axioms longPairOutputWindow_finite_dot
#print axioms longPairOutputWindow_length_dot
#print axioms longPairKernel_row_of_pointwise_dot
#print axioms activeLongCells_count_dot
#print axioms nearLongSmallCells_count_dot
end Wigner.PaperOneTrapasso
