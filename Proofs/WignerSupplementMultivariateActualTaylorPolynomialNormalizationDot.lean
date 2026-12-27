module
public import WignerSupplementOrdinaryTaylorCoefficientDot
public import Mathlib.Analysis.Analytic.Constructions

@[expose] public section

namespace Wigner.SupplementPV.AnalyticGerms

open Filter Wigner.SupplementPV.AnalyticWordControlDot
open scoped BigOperators ContDiff Topology Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Actual ordinary Taylor polynomial of one real-time vector curve,
with the literal 1/n! derivative normalization. -/
noncomputable def paperMultiOrdinaryTaylorPolynomialDot (N : ℕ) (f : ℝ→E) (t : ℝ) : E :=
  ∑ n∈Finset.range (N+1),t^n • ordinaryTaylorCoeffDot f n

theorem paperMultiOrdinaryTaylorCoeff_power_dot (n j : ℕ) :
    ordinaryTaylorCoeffDot (fun t : ℝ => t^j) n=if n=j then 1 else 0 := by
  classical
  unfold ordinaryTaylorCoeffDot
  rw [iteratedDeriv_fun_pow_zero]
  by_cases h : n=j
  · subst n
    simp [smul_eq_mul, Nat.factorial_ne_zero]
  · simp [h]

/-- Exact ordinary Taylor coefficient shift by the literal monomial t^j.
Uses the already machine-verified ordinary derivative Leibniz convolution. -/
theorem paperMultiOrdinaryTaylorCoeff_power_mul_dot (a : ℝ→ℝ) (ha : ContDiffAt ℝ ∞ a 0)
    (n j : ℕ) :
    ordinaryTaylorCoeffDot (fun t : ℝ => t^j*a t) n =
      if j≤n then ordinaryTaylorCoeffDot a (n-j) else 0 := by
  classical
  have hPow : ContDiffAt ℝ ∞ (fun t : ℝ => t^j) 0 := (analyticAt_id.pow j).contDiffAt
  rw [ordinaryTaylorCoeff_mul_dot _ a n hPow ha]
  simp_rw [paperMultiOrdinaryTaylorCoeff_power_dot]
  by_cases h : j≤n
  · rw [ite_eq_left h,Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (Nat.lt_succ_of_le h))]
    · rw [ite_eq_left rfl,one_mul]
    · intro k _ hk
      rw [ite_eq_right hk,zero_mul]
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro k hk
    have hkj : k≠j := fun he => h (he ▸ Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    rw [ite_eq_right hkj,zero_mul]

theorem paperMultiOrdinaryTaylorCoeff_weighted_const_dot (a : ℝ→ℝ) (ha : ContDiffAt ℝ ∞ a 0)
    (v : E) (n j : ℕ) :
    ordinaryTaylorCoeffDot (fun t : ℝ => a t • (t^j • v)) n =
      (if j≤n then ordinaryTaylorCoeffDot a (n-j) else 0) • v := by
  let L := ContinuousLinearMap.toSpanSingleton ℝ v
  have hPow : ContDiffAt ℝ ∞ (fun t : ℝ => t^j) 0 := (analyticAt_id.pow j).contDiffAt
  have hfun : (fun t : ℝ => a t • (t^j • v))=fun t => L (t^j*a t) := by
    funext t
    change a t • (t^j • v)=(t^j*a t) • v
    rw [smul_smul,mul_comm]
  rw [hfun,ordinaryTaylorCoeff_clm_comp_dot L _ n (hPow.mul ha),
    paperMultiOrdinaryTaylorCoeff_power_mul_dot a ha n j]
  rfl

theorem paperMultiOrdinaryTaylorCoeff_finset_sum_dot {I : Type*}
    (S : Finset I) (f : I→ℝ→E) (hf : ∀ i∈S,ContDiffAt ℝ ∞ (f i) 0) (n : ℕ) :
    ordinaryTaylorCoeffDot (fun t => ∑ i∈S,f i t) n =
      ∑ i∈S,ordinaryTaylorCoeffDot (f i) n := by
  unfold ordinaryTaylorCoeffDot
  rw [iteratedDeriv_fun_sum (fun i hi => (hf i hi).of_le (by simp)),Finset.smul_sum]

theorem paperMultiOrdinaryTaylorPolynomial_finset_sum_dot {I : Type*}
    (S : Finset I) (f : I→ℝ→E) (hf : ∀ i∈S,ContDiffAt ℝ ∞ (f i) 0) (N : ℕ) (t : ℝ) :
    paperMultiOrdinaryTaylorPolynomialDot N (fun z => ∑ i∈S,f i z) t=
      ∑ i∈S,paperMultiOrdinaryTaylorPolynomialDot N (f i) t := by
  unfold paperMultiOrdinaryTaylorPolynomialDot
  simp_rw [paperMultiOrdinaryTaylorCoeff_finset_sum_dot S f hf,Finset.smul_sum]
  exact Finset.sum_comm

theorem paperMultiOrdinaryTaylorPolynomial_congr_dot {f g : ℝ→E}
    (he : f=ᶠ[𝓝 0]g) (N : ℕ) (t : ℝ) :
    paperMultiOrdinaryTaylorPolynomialDot N f t=paperMultiOrdinaryTaylorPolynomialDot N g t := by
  unfold paperMultiOrdinaryTaylorPolynomialDot
  simp only [ordinaryTaylorCoeff_congr_dot he]

/-- The exact finite Taylor polynomial of t^j a(t) times a fixed vector
is t^j times the actual Taylor polynomial of a through degree N-j.
All discarded terms have no coefficient through order N. The proof is
a finite index subset/reindexing equality after actual ordinary
coefficient uniqueness, not formal or analytic infinite division. -/
theorem paperMultiOrdinaryTaylorPolynomial_weighted_const_dot
    (a : ℝ→ℝ) (ha : ContDiffAt ℝ ∞ a 0) (v : E) (N j : ℕ) (hj : j≤N) (t : ℝ) :
    paperMultiOrdinaryTaylorPolynomialDot N (fun z => a z • (z^j • v)) t =
      paperMultiOrdinaryTaylorPolynomialDot (N-j) a t • (t^j • v) := by
  classical
  let S := Finset.range (N-j+1)
  let T := Finset.range (N+1)
  let e (k : ℕ) := j+k
  let G (n : ℕ) := t^n • ((if j≤n then ordinaryTaylorCoeffDot a (n-j) else 0) • v)
  have he : Function.Injective e := fun k l h => Nat.add_left_cancel h
  have hSub : S.image e⊆T := by
    intro n hn
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hn
    have hk' := Finset.mem_range.mp hk
    apply Finset.mem_range.mpr
    change j+k<N+1
    omega
  have hZero (n) (hn : n∈T) (hn' : n∉S.image e) : G n=0 := by
    have hn'₀ : ¬j≤n := by
      intro hnJ
      apply hn'
      have hnN := Finset.mem_range.mp hn
      refine Finset.mem_image.mpr ⟨n-j,Finset.mem_range.mpr (by omega),?_⟩
      exact Nat.add_sub_of_le hnJ
    simp only [G,ite_eq_right hn'₀,zero_smul,smul_zero]
  unfold paperMultiOrdinaryTaylorPolynomialDot
  simp_rw [paperMultiOrdinaryTaylorCoeff_weighted_const_dot a ha v]
  change (∑ n∈T,G n) = (∑ k∈S,t^k • ordinaryTaylorCoeffDot a k) • (t^j • v)
  rw [← Finset.sum_subset hSub hZero,Finset.sum_image he.injOn,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro k hk
  change t^(j+k) • ((if j≤j+k then ordinaryTaylorCoeffDot a (j+k-j) else 0) • v)=_
  rw [ite_eq_left (Nat.le_add_right _ _),Nat.add_sub_cancel_left,pow_add]
  simp only [smul_eq_mul,smul_smul]
  congr 1
  ring

theorem paperMultiOrdinaryTaylorPolynomial_zero_dot (N : ℕ) (a : ℝ→ℝ) :
    paperMultiOrdinaryTaylorPolynomialDot N a 0=a 0 := by
  classical
  unfold paperMultiOrdinaryTaylorPolynomialDot
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.zero_lt_succ N))]
  · simp only [pow_zero,one_smul,ordinaryTaylorCoeff_zero_dot]
  · intro n _ hne
    simp only [zero_pow hne,zero_smul]

#print axioms paperMultiOrdinaryTaylorCoeff_power_dot
#print axioms paperMultiOrdinaryTaylorCoeff_power_mul_dot
#print axioms paperMultiOrdinaryTaylorCoeff_weighted_const_dot
#print axioms paperMultiOrdinaryTaylorCoeff_finset_sum_dot
#print axioms paperMultiOrdinaryTaylorPolynomial_finset_sum_dot
#print axioms paperMultiOrdinaryTaylorPolynomial_congr_dot
#print axioms paperMultiOrdinaryTaylorPolynomial_weighted_const_dot
#print axioms paperMultiOrdinaryTaylorPolynomial_zero_dot

end Wigner.SupplementPV.AnalyticGerms
