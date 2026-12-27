module
public import PaperOneTrapassoDyadicSummation
public import PaperOneCotlarStein

@[expose] public section

/-!
# Actual finite positive long-scale Cotlar--Stein bound

The finite family consists of the literal scale-summed rectangle
operators, on widths exactly 2^k. The two verified-form cross
product estimates imply true Cotlar--Stein row and column sums
using the finite integer-distance geometric estimate. Applying
the native-audited Apache-2.0 Roos theorem then summing the
dyadic separation scales gives a uniform operator bound for
every finite positive long truncation. No external analytic
operator bound is introduced here.
-/
noncomputable section
namespace Wigner.PaperOneTrapasso
open Set ContinuousLinearMap
open scoped BigOperators

def positiveLongDyadicOperatorDot {ι : Type*} (cells : ℤ→Finset ι)
    (γ : ℝ→ℝ) (hγ : Continuous γ) (a : ℤ→ι→ℝ)
    (N ε : ℝ) (hN : 0<N) (k : ℤ) : PhysicalKernelL2Dot→L[ℂ]PhysicalKernelL2Dot :=
  positiveLongScaleOperatorDot (cells k) γ hγ (a k) (dyadicScaleDot k) N ε
    (dyadicScale_pos_dot k) hN

theorem adjoint_comp_norm_swap_dot (A B : PhysicalKernelL2Dot→L[ℂ]PhysicalKernelL2Dot) :
    ‖A.adjoint.comp B‖=‖B.adjoint.comp A‖ ∧
    ‖A.comp B.adjoint‖=‖B.comp A.adjoint‖ := by
  constructor
  · calc
      _ = ‖(A.adjoint.comp B).adjoint‖ := (LinearIsometryEquiv.norm_map adjoint _).symm
      _ = _ := by rw [adjoint_comp,adjoint_adjoint]
  · calc
      _ = ‖(A.comp B.adjoint).adjoint‖ := (LinearIsometryEquiv.norm_map adjoint _).symm
      _ = _ := by rw [adjoint_comp,adjoint_adjoint]

theorem int_distance_symm_dot (k l : ℤ) : (k-l).natAbs=(l-k).natAbs := by
  calc
    _ = (-(k-l)).natAbs := (Int.natAbs_neg _).symm
    _ = _ := by rw [neg_sub]

/-- Both true squared-entry Cotlar weights for ordered dyadic
cell scales, then via the true Hilbert adjoint for the other order. -/
theorem longDyadic_cotlar_entry_dot {ι : Type*} (cells : ℤ→Finset ι)
    (γ γ' κ : ℝ→ℝ) (hGamma : Continuous γ) (a : ℤ→ι→ℝ)
    {N ε : ℝ} (hN : 1≤N) (hε : 0<ε)
    (hD : ∀ k,(↑(cells k) : Set ι).PairwiseDisjoint
      (fun i=>Ico (a k i) (a k i+dyadicScaleDot k)))
    (hOrder : ∀ k l,∀ i∈cells k,∀ j∈cells l,
      a k i+dyadicScaleDot k≤a l j ∨ a l j+dyadicScaleDot l≤a k i ∨
        (a k i=a l j ∧ a k i+dyadicScaleDot k=a l j+dyadicScaleDot l))
    (hγ : ∀ q,HasDerivAt γ (γ' q) q) (hγ' : ∀ q,HasDerivAt γ' (κ q) q)
    (hκ : Continuous κ) (hκ0 : ∀ q,0≤κ q)
    (hStop : ∀ k,∀ i∈cells k,(dyadicScaleDot k)^2*
      (∫ q in cellTripleDot (a k i) (a k i+dyadicScaleDot k),κ q)≤1)
    (hBad : ∀ k,∀ i∈cells k,1<4*(dyadicScaleDot k)^2*
      (∫ q in cellNonupleDot (a k i) (a k i+dyadicScaleDot k),κ q))
    (k l : ℤ) :
    Real.sqrt ‖(positiveLongDyadicOperatorDot cells γ hGamma a N ε (by linarith) k).adjoint.comp
        (positiveLongDyadicOperatorDot cells γ hGamma a N ε (by linarith) l)‖≤
      (18/sixteenthRootDot N)*longGeometricRatioDot^((l-k).natAbs) ∧
    Real.sqrt ‖(positiveLongDyadicOperatorDot cells γ hGamma a N ε (by linarith) k).comp
        (positiveLongDyadicOperatorDot cells γ hGamma a N ε (by linarith) l).adjoint‖≤
      (18/sixteenthRootDot N)*longGeometricRatioDot^((l-k).natAbs) := by
  have hN0 : 0<N := by linarith
  let T := positiveLongDyadicOperatorDot cells γ hGamma a N ε hN0
  have hOrdered (i j : ℤ) (hji : j ≤ i) :
      Real.sqrt ‖(T i).adjoint.comp (T j)‖≤
          (18/sixteenthRootDot N)*longGeometricRatioDot^((i-j).natAbs) ∧
      Real.sqrt ‖(T i).comp (T j).adjoint‖≤
          (18/sixteenthRootDot N)*longGeometricRatioDot^((i-j).natAbs) := by
    have hPair := longScale_pair_operator_bound_dot (cells i) (cells j) γ γ' κ hGamma (a i) (a j)
      (dyadicScale_pos_dot i) (dyadicScale_pos_dot j) (dyadicScale_monotone_dot hji)
      hN hε (hD i) (hD j) (hOrder i j) hγ hγ' hκ hκ0 (hStop i) (hStop j) (hBad j)
    have hq : 0<N*(dyadicScaleDot i/dyadicScaleDot j) :=
      mul_pos hN0 (div_pos (dyadicScale_pos_dot i) (dyadicScale_pos_dot j))
    refine ⟨?_,?_⟩
    · exact (sixthScale_sqrt_operator_bound_dot hq (norm_nonneg _) hPair.2).trans_eq
        (sixthScale_dyadic_weight_dot hN0 hji)
    · exact (sixthScale_sqrt_operator_bound_dot hq (norm_nonneg _) hPair.1).trans_eq
        (sixthScale_dyadic_weight_dot hN0 hji)
  change Real.sqrt ‖(T k).adjoint.comp (T l)‖≤_ ∧ Real.sqrt ‖(T k).comp (T l).adjoint‖≤_
  by_cases hl : l≤k
  · simpa only [int_distance_symm_dot k l] using hOrdered k l hl
  · have h := hOrdered l k (le_of_not_ge hl)
    have he := adjoint_comp_norm_swap_dot (T k) (T l)
    rw [he.1,he.2]
    exact h

/-- Actual Cotlar bound for all finite integer families of positive
long scale operators with fixed separation parameter N. -/
theorem longDyadic_cotlar_norm_dot {ι : Type*} (I : Finset ℤ) (cells : ℤ→Finset ι)
    (γ γ' κ : ℝ→ℝ) (hGamma : Continuous γ) (a : ℤ→ι→ℝ)
    {N ε : ℝ} (hN : 1≤N) (hε : 0<ε)
    (hD : ∀ k,(↑(cells k) : Set ι).PairwiseDisjoint
      (fun i=>Ico (a k i) (a k i+dyadicScaleDot k)))
    (hOrder : ∀ k l,∀ i∈cells k,∀ j∈cells l,
      a k i+dyadicScaleDot k≤a l j ∨ a l j+dyadicScaleDot l≤a k i ∨
        (a k i=a l j ∧ a k i+dyadicScaleDot k=a l j+dyadicScaleDot l))
    (hγ : ∀ q,HasDerivAt γ (γ' q) q) (hγ' : ∀ q,HasDerivAt γ' (κ q) q)
    (hκ : Continuous κ) (hκ0 : ∀ q,0≤κ q)
    (hStop : ∀ k,∀ i∈cells k,(dyadicScaleDot k)^2*
      (∫ q in cellTripleDot (a k i) (a k i+dyadicScaleDot k),κ q)≤1)
    (hBad : ∀ k,∀ i∈cells k,1<4*(dyadicScaleDot k)^2*
      (∫ q in cellNonupleDot (a k i) (a k i+dyadicScaleDot k),κ q)) :
    ‖∑ k∈I,positiveLongDyadicOperatorDot cells γ hGamma a N ε (by linarith) k‖≤
      (18/sixteenthRootDot N)*(2/(1-longGeometricRatioDot)) := by
  have hN0 : 0<N := by linarith
  let T := positiveLongDyadicOperatorDot cells γ hGamma a N ε hN0
  let P := 18/sixteenthRootDot N
  let A := P*(2/(1-longGeometricRatioDot))
  have hP : 0≤P := div_nonneg (by norm_num) (sixteenthRoot_pos_dot hN0).le
  have hratio := longGeometricRatio_pos_lt_one_dot
  have hA : 0≤A := mul_nonneg hP (div_nonneg (by norm_num) (sub_nonneg.mpr hratio.2.le))
  have hEntry (i j : ℤ) :
      Real.sqrt ‖(T i).adjoint.comp (T j)‖≤P*longGeometricRatioDot^((j-i).natAbs) ∧
      Real.sqrt ‖(T i).comp (T j).adjoint‖≤P*longGeometricRatioDot^((j-i).natAbs) :=
    longDyadic_cotlar_entry_dot cells γ γ' κ hGamma a hN hε hD hOrder hγ hγ' hκ hκ0 hStop hBad i j
  have hSumWeight (i : ℤ) : (∑ j∈I,P*longGeometricRatioDot^((j-i).natAbs))≤A := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (finite_int_distance_geometric_bound_dot I i hratio.1.le hratio.2) hP
  exact Auto.CotlarStein.norm_sum_le_of_cotlar_stein T (s:=I) hA
    (fun i _=>(Finset.sum_le_sum fun j _=>(hEntry i j).1).trans (hSumWeight i))
    (fun i _=>(Finset.sum_le_sum fun j _=>(hEntry i j).2).trans (hSumWeight i))

/-- A second finite geometric sum over the actual positive dyadic
separation parameters N=2^n keeps the full long contribution bounded
by an absolute constant, independently of both finite selections. -/
theorem longDyadic_double_sum_norm_dot {ι : Type*} (J : Finset ℕ) (I : Finset ℤ)
    (cells : ℤ→Finset ι) (γ γ' κ : ℝ→ℝ) (hGamma : Continuous γ) (a : ℤ→ι→ℝ)
    {ε : ℝ} (hε : 0<ε)
    (hD : ∀ k,(↑(cells k) : Set ι).PairwiseDisjoint
      (fun i=>Ico (a k i) (a k i+dyadicScaleDot k)))
    (hOrder : ∀ k l,∀ i∈cells k,∀ j∈cells l,
      a k i+dyadicScaleDot k≤a l j ∨ a l j+dyadicScaleDot l≤a k i ∨
        (a k i=a l j ∧ a k i+dyadicScaleDot k=a l j+dyadicScaleDot l))
    (hγ : ∀ q,HasDerivAt γ (γ' q) q) (hγ' : ∀ q,HasDerivAt γ' (κ q) q)
    (hκ : Continuous κ) (hκ0 : ∀ q,0≤κ q)
    (hStop : ∀ k,∀ i∈cells k,(dyadicScaleDot k)^2*
      (∫ q in cellTripleDot (a k i) (a k i+dyadicScaleDot k),κ q)≤1)
    (hBad : ∀ k,∀ i∈cells k,1<4*(dyadicScaleDot k)^2*
      (∫ q in cellNonupleDot (a k i) (a k i+dyadicScaleDot k),κ q)) :
    ‖∑ n∈J,∑ k∈I,positiveLongDyadicOperatorDot cells γ hGamma a ((2:ℝ)^n) ε (by positivity) k‖≤
      36/(1-longGeometricRatioDot)^2 := by
  let r := longGeometricRatioDot
  have hr := longGeometricRatio_pos_lt_one_dot
  have hDeno : 0<1-r := sub_pos.mpr hr.2
  have hPart (n : ℕ) : ‖∑ k∈I,positiveLongDyadicOperatorDot cells γ hGamma a ((2:ℝ)^n) ε
      (by positivity) k‖≤(36/(1-r))*r^n := by
    have hN : (1:ℝ)≤(2:ℝ)^n := one_le_pow₀ (by norm_num)
    have h := longDyadic_cotlar_norm_dot I cells γ γ' κ hGamma a hN hε hD hOrder hγ hγ' hκ hκ0 hStop hBad
    refine h.trans_eq ?_
    rw [sixteenthRoot_pow_dot (by norm_num : (0:ℝ)≤2)]
    change (18/(sixteenthRootDot 2)^n)*(2/(1-r))=(36/(1-r))*(1/sixteenthRootDot 2)^n
    rw [div_pow,one_pow]
    field_simp [ne_of_gt hDeno,ne_of_gt (sixteenthRoot_pos_dot (by norm_num : (0:ℝ)<2))] <;> ring
  have hG := finite_geometric_image_bound_dot J id (fun _ _ _ _ h=>h) hr.1.le hr.2
  have hC : 0≤36/(1-r) := by positivity
  calc
    _ ≤ ∑ n∈J,‖∑ k∈I,positiveLongDyadicOperatorDot cells γ hGamma a ((2:ℝ)^n) ε (by positivity) k‖ :=
      norm_sum_le J _
    _ ≤ ∑ n∈J,(36/(1-r))*r^n := Finset.sum_le_sum fun n _=>hPart n
    _ = (36/(1-r))*(∑ n∈J,r^n) := (Finset.mul_sum ..).symm
    _ ≤ (36/(1-r))*(1/(1-r)) := mul_le_mul_of_nonneg_left hG hC
    _ = _ := by change (36/(1-r))*(1/(1-r))=36/(1-r)^2; field_simp [hDeno.ne'] <;> ring

#print axioms adjoint_comp_norm_swap_dot
#print axioms int_distance_symm_dot
#print axioms longDyadic_cotlar_entry_dot
#print axioms longDyadic_cotlar_norm_dot
#print axioms longDyadic_double_sum_norm_dot
end Wigner.PaperOneTrapasso
