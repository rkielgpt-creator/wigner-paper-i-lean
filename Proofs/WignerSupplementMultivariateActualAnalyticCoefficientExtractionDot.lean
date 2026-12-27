module
public import WignerSupplementMultivariateConvergentArrayAnalyticDot
public import Mathlib.Logic.Equiv.Set
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.LinearAlgebra.Multilinear.Basic

@[expose] public section

namespace Wigner.SupplementPV.AnalyticGerms

open Filter
open scoped BigOperators ENNReal NNReal Classical Topology

/-- The actual coordinate basis of the finite real parameter space. -/
noncomputable def paperMultiAxisDot {n : ℕ} (i : Fin n) : Fin n → ℝ := Pi.single i 1

theorem paperMultiAxis_expand_dot {n : ℕ} (x : Fin n → ℝ) :
    (∑ i, x i • paperMultiAxisDot i) = x := by
  classical
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp [paperMultiAxisDot, Pi.single_eq_same]
  · intro i _ hi
    simp [paperMultiAxisDot, Pi.single_eq_of_ne hi.symm]
  · simp

theorem paperMultiAxis_norm_dot {n : ℕ} (i : Fin n) :
    ‖paperMultiAxisDot i‖ ≤ 1 := by
  classical
  apply (pi_norm_le_iff_of_nonneg (by norm_num : 0 ≤ (1:ℝ))).2
  intro j
  by_cases h : j=i
  · subst j
    simp [paperMultiAxisDot, Pi.single_eq_same]
  · simp [paperMultiAxisDot, Pi.single_eq_of_ne h]

/-- Multiplicity multi-index of an actual word of coordinate directions. -/
noncomputable def paperMultiWordExponentDot {n d : ℕ} (v : Fin d → Fin n) :
    PaperMultiExponentDot n := by
  classical
  exact fun i => Fintype.card {j : Fin d // v j=i}

theorem paperMultiWordExponent_degree_dot {n d : ℕ} (v : Fin d → Fin n) :
    paperMultiTotalDegreeDot (paperMultiWordExponentDot v) = d := by
  classical
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv v)
  simpa only [Fintype.card_sigma, Fintype.card_fin, paperMultiTotalDegreeDot,
    paperMultiWordExponentDot] using h

theorem paperMultiWordExponent_monomial_dot {n d : ℕ} (v : Fin d → Fin n)
    (x : Fin n → ℝ) :
    (∏ j : Fin d, x (v j)) = paperMultiMonomialDot (paperMultiWordExponentDot v) x := by
  classical
  calc
    (∏ j : Fin d, x (v j)) =
        ∏ z : (Σ i : Fin n, {j : Fin d // v j=i}), x z.1 :=
      (Fintype.prod_equiv (Equiv.sigmaFiberEquiv v) _ _
        (fun z => congrArg x z.2.2.symm)).symm
    _ = ∏ i : Fin n, ∏ _ : {j : Fin d // v j=i}, x i := Fintype.prod_sigma _
    _ = paperMultiMonomialDot (paperMultiWordExponentDot v) x := by
      simp only [paperMultiWordExponentDot,paperMultiMonomialDot,Finset.prod_const,Finset.card_univ]

/-- Actual ordinary monomial coefficient, obtained by collecting all words
of the relevant homogeneous multilinear map with the same multiplicities. -/
noncomputable def paperMultiFormalCoeffDot {n : ℕ}
    (P : FormalMultilinearSeries ℝ (Fin n → ℝ) ℝ)
    (a : PaperMultiExponentDot n) : ℝ := by
  classical
  exact ∑ v : Fin (paperMultiTotalDegreeDot a) → Fin n,
    if paperMultiWordExponentDot v = a then
      P (paperMultiTotalDegreeDot a) (fun j => paperMultiAxisDot (v j)) else 0

theorem paperMultiFormalCoeff_slice_dot {n d : ℕ}
    (P : FormalMultilinearSeries ℝ (Fin n → ℝ) ℝ) (a : PaperMultiExponentDot n)
    (h : paperMultiTotalDegreeDot a=d) :
    paperMultiFormalCoeffDot P a =
      ∑ v : Fin d → Fin n, if paperMultiWordExponentDot v=a then
        P d (fun j => paperMultiAxisDot (v j)) else 0 := by
  subst d
  rfl

/-- Exact finite regrouping by word multiplicity, with no assumptions about
symmetry of the original multilinear maps. -/
theorem paperMultiWordGroup_sum_dot {n d : ℕ}
    (c : (Fin d → Fin n) → ℝ) (b : PaperMultiExponentDot n → ℝ) :
    (∑ a : paperMultiDegreeSliceDot n d,
      (∑ v : Fin d → Fin n, if paperMultiWordExponentDot v=a.1 then c v else 0) * b a.1) =
      ∑ v : Fin d → Fin n, c v * b (paperMultiWordExponentDot v) := by
  classical
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  let a : paperMultiDegreeSliceDot n d := ⟨paperMultiWordExponentDot v,
    (paperMultiDegreeSlice_mem_dot _).mpr (paperMultiWordExponent_degree_dot v)⟩
  rw [Finset.sum_eq_single a]
  · simp [a]
  · intro a' _ hne
    have hn : paperMultiWordExponentDot v ≠ a'.1 := fun he =>
      hne (Subtype.ext he.symm)
    simp [hn]
  · simp

/-- The actual diagonal homogeneous polynomial of P_d is precisely the
finite coefficient slice of the collected multivariate array. -/
theorem paperMultiFormalCoeff_diag_dot {n : ℕ}
    (P : FormalMultilinearSeries ℝ (Fin n → ℝ) ℝ) (d : ℕ) (x : Fin n → ℝ) :
    P d (fun _ => x) =
      ∑ a : paperMultiDegreeSliceDot n d, paperMultiFormalCoeffDot P a.1 *
        paperMultiMonomialDot a.1 x := by
  classical
  have hExp : P d (fun _ => x) =
      ∑ v : Fin d → Fin n, P d (fun j => x (v j) • paperMultiAxisDot (v j)) := by
    calc
      P d (fun _ => x) =
          P d (fun _ : Fin d => ∑ i, x i • paperMultiAxisDot i) := by
        rw [paperMultiAxis_expand_dot]
      _ = _ := (P d).toMultilinearMap.map_sum
        (fun (_ : Fin d) i => x i • paperMultiAxisDot i)
  rw [hExp]
  calc
    (∑ v : Fin d → Fin n, P d (fun j => x (v j) • paperMultiAxisDot (v j))) =
        ∑ v : Fin d → Fin n, P d (fun j => paperMultiAxisDot (v j)) *
          paperMultiMonomialDot (paperMultiWordExponentDot v) x := by
      apply Finset.sum_congr rfl
      intro v _
      have hs := (P d).toMultilinearMap.map_smul_univ
        (fun j => x (v j)) (fun j => paperMultiAxisDot (v j))
      change P d (fun j => x (v j) • paperMultiAxisDot (v j)) =
        (∏ j, x (v j)) • P d (fun j => paperMultiAxisDot (v j)) at hs
      rw [hs, paperMultiWordExponent_monomial_dot, smul_eq_mul, mul_comm]
    _ = _ := by
      rw [← paperMultiWordGroup_sum_dot
        (fun v : Fin d → Fin n => P d (fun j => paperMultiAxisDot (v j)))
        (fun a => paperMultiMonomialDot a x)]
      apply Finset.sum_congr rfl
      intro a _
      rw [paperMultiFormalCoeff_slice_dot P a.1 ((paperMultiDegreeSlice_mem_dot a.1).mp a.2)]

theorem paperMultiFormalWord_norm_dot {n : ℕ}
    (P : FormalMultilinearSeries ℝ (Fin n → ℝ) ℝ) (d : ℕ) (v : Fin d → Fin n) :
    |P d (fun j => paperMultiAxisDot (v j))| ≤ ‖P d‖ := by
  rw [← Real.norm_eq_abs]
  calc
    ‖P d (fun j => paperMultiAxisDot (v j))‖ ≤
        ‖P d‖ * ∏ j, ‖paperMultiAxisDot (v j)‖ := (P d).le_opNorm _
    _ ≤ ‖P d‖ * 1 := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have h : (∏ j, ‖paperMultiAxisDot (v j)‖) ≤ ∏ _ : Fin d, (1:ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => paperMultiAxis_norm_dot (v j))
      simpa using h
    _ = ‖P d‖ := mul_one _

/-- All absolute coefficients of one degree have total size at most the
number of coordinate words times the multilinear operator norm. -/
theorem paperMultiFormalCoeff_slice_bound_dot {n : ℕ}
    (P : FormalMultilinearSeries ℝ (Fin n → ℝ) ℝ) (d : ℕ) :
    (∑ a : paperMultiDegreeSliceDot n d, |paperMultiFormalCoeffDot P a.1|) ≤
      (n:ℝ)^d*‖P d‖ := by
  classical
  calc
    (∑ a : paperMultiDegreeSliceDot n d, |paperMultiFormalCoeffDot P a.1|) ≤
        ∑ a : paperMultiDegreeSliceDot n d, ∑ v : Fin d → Fin n,
          if paperMultiWordExponentDot v=a.1 then ‖P d‖ else 0 := by
      apply Finset.sum_le_sum
      intro a _
      rw [paperMultiFormalCoeff_slice_dot P a.1 ((paperMultiDegreeSlice_mem_dot a.1).mp a.2),
        ← Real.norm_eq_abs]
      refine (norm_sum_le _ _).trans ?_
      apply Finset.sum_le_sum
      intro v _
      by_cases h : paperMultiWordExponentDot v=a.1
      · simp only [h, ite_true]
        simpa only [Real.norm_eq_abs] using paperMultiFormalWord_norm_dot P d v
      · simp [h]
    _ = ∑ _ : Fin d → Fin n, ‖P d‖ := by
      simpa only [mul_one] using
        (paperMultiWordGroup_sum_dot (fun _ : Fin d → Fin n => ‖P d‖)
          (fun _ : PaperMultiExponentDot n => (1:ℝ)))
    _ = (n:ℝ)^d*‖P d‖ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_pow]

theorem paperRealNonnegativeSigma_summable_dot {I : Type*} {J : I → Type*}
    [∀ i, Fintype (J i)] (a : (Σ i, J i) → ℝ) (ha : ∀ k, 0 ≤ a k)
    (hs : Summable (fun i => ∑ j : J i, a ⟨i,j⟩)) : Summable a := by
  let b : (Σ i, J i) → ℝ≥0 := fun k => ⟨a k, ha k⟩
  have hb : Summable b := by
    apply NNReal.summable_sigma.mpr
    refine ⟨fun i => (hasSum_fintype _).summable, ?_⟩
    apply NNReal.summable_coe.mp
    convert hs using 1
    funext i
    rw [tsum_fintype, NNReal.coe_sum]
    rfl
  exact NNReal.summable_coe.mpr hb

/-- Any actual formal multilinear power series of positive radius gives
ordinary real monomial coefficients with positive-radius absolute summability.
The loss from coordinate expansion is at most n^d at total degree d. -/
theorem paperMultiFormalCoeff_convergent_dot {n : ℕ}
    (P : FormalMultilinearSeries ℝ (Fin n → ℝ) ℝ) (hP : 0 < P.radius) :
    paperMultiConvergentScalarDot (paperMultiFormalCoeffDot P) := by
  obtain ⟨C,K,hC,hK,hGrowth⟩ := P.le_mul_pow_of_radius_pos hP
  let K₀ : ℝ := ((n:ℝ)+1)*K
  let r : ℝ := (2*K₀)⁻¹
  have hK₀ : 0 < K₀ := by dsimp [K₀]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hEq : K₀*r=(1/2:ℝ) := by
    dsimp [r]
    rw [mul_inv_rev]
    calc
      K₀*(K₀⁻¹*2⁻¹) = (K₀*K₀⁻¹)*2⁻¹ := (mul_assoc K₀ K₀⁻¹ (2:ℝ)⁻¹).symm
      _ = (1/2:ℝ) := by simp [hK₀.ne',one_div]
  have hkr : (n:ℝ)*K*r ≤ (1/2:ℝ) := by
    calc
      (n:ℝ)*K*r ≤ K₀*r := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith : (n:ℝ) ≤ (n:ℝ)+1) hK.le) hr.le
      _ = _ := hEq
  have hbound (d : ℕ) :
      (∑ a : paperMultiDegreeSliceDot n d, |paperMultiFormalCoeffDot P a.1| *
        r^paperMultiTotalDegreeDot a.1) ≤ C*(1/2:ℝ)^d := by
    have he : ∀ a : paperMultiDegreeSliceDot n d, paperMultiTotalDegreeDot a.1=d :=
      fun a => (paperMultiDegreeSlice_mem_dot a.1).mp a.2
    simp only [he, ← Finset.sum_mul]
    calc
      (∑ a : paperMultiDegreeSliceDot n d, |paperMultiFormalCoeffDot P a.1|)*r^d ≤
          ((n:ℝ)^d*‖P d‖)*r^d :=
        mul_le_mul_of_nonneg_right (paperMultiFormalCoeff_slice_bound_dot P d) (pow_nonneg hr.le _)
      _ ≤ ((n:ℝ)^d*(C*K^d))*r^d := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hGrowth d) (by positivity)) (pow_nonneg hr.le _)
      _ = C*((n:ℝ)*K*r)^d := by rw [mul_pow,mul_pow]; ring
      _ ≤ C*(1/2:ℝ)^d := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hkr _) hC.le
  have hMajor : Summable (fun d : ℕ => C*(1/2:ℝ)^d) :=
    (summable_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖<1)).mul_left C
  have hOuter : Summable (fun d : ℕ => ∑ a : paperMultiDegreeSliceDot n d,
      |paperMultiFormalCoeffDot P a.1| *r^paperMultiTotalDegreeDot a.1) :=
    hMajor.of_nonneg_of_le (fun d => Finset.sum_nonneg (fun a _ => by positivity)) hbound
  have hσ : Summable (fun p : Σ d : ℕ, paperMultiDegreeSliceDot n d =>
      |paperMultiFormalCoeffDot P p.2.1| *r^paperMultiTotalDegreeDot p.2.1) :=
    paperRealNonnegativeSigma_summable_dot _ (fun _ => by positivity) hOuter
  exact ⟨r,hr,(paperMultiDegreeEquivDot n).summable_iff.mp hσ⟩

/-- Genuine analytic germ extraction: an actual Mathlib AnalyticAt function
agrees locally with the evaluation of a truly convergent ordinary multivariate
coefficient array. No formal analytic-germ isomorphism is postulated. -/
theorem paperMultiAnalyticAt_scalar_coeff_exists_dot {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (hf : AnalyticAt ℝ f 0) :
    ∃ a : PaperMultiExponentDot n → ℝ,
      paperMultiConvergentScalarDot a ∧ f =ᶠ[𝓝 0] paperMultiScalarEvalDot a := by
  obtain ⟨P,R,hP⟩ := hf
  let a := paperMultiFormalCoeffDot P
  have ha : paperMultiConvergentScalarDot a := paperMultiFormalCoeff_convergent_dot P hP.radius_pos
  obtain ⟨r,hr,hS⟩ := ha
  let r' : ℝ≥0 := ⟨r,hr.le⟩
  have hr' : 0 < r' := hr
  have hActual := paperMultiScalarEval_hasFPowerSeriesOnBall_dot a r' hr' hS
  refine ⟨a,⟨r,hr,hS⟩,?_⟩
  filter_upwards [Metric.eball_mem_nhds (0:(Fin n→ℝ)) hP.r_pos,
    Metric.eball_mem_nhds (0:(Fin n→ℝ)) hActual.r_pos] with x hx hx'
  have hOld := hP.hasSum hx
  have hNew := hActual.hasSum hx'
  have he : (fun d : ℕ => P d (fun _ => x)) =
      (fun d : ℕ => paperMultiScalarFormalSeriesDot a d (fun _ => x)) := by
    funext d
    rw [paperMultiFormalCoeff_diag_dot, paperMultiScalarFormalSeries_diag_dot]
  rw [he] at hOld
  simpa only [zero_add] using hOld.unique hNew

#print axioms paperMultiAxis_expand_dot
#print axioms paperMultiAxis_norm_dot
#print axioms paperMultiWordExponent_degree_dot
#print axioms paperMultiWordExponent_monomial_dot
#print axioms paperMultiFormalCoeff_slice_dot
#print axioms paperMultiWordGroup_sum_dot
#print axioms paperMultiFormalCoeff_diag_dot
#print axioms paperMultiFormalCoeff_slice_bound_dot
#print axioms paperRealNonnegativeSigma_summable_dot
#print axioms paperMultiFormalCoeff_convergent_dot
#print axioms paperMultiAnalyticAt_scalar_coeff_exists_dot

end Wigner.SupplementPV.AnalyticGerms
