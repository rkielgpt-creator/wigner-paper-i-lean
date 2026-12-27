module
public import WignerSupplementMultivariateActualUniqueAnalyticCoefficientsDot
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

@[expose] public section

namespace Wigner.SupplementPV.AnalyticGerms

open Filter
open scoped BigOperators ENNReal NNReal Classical Topology

local instance : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩

theorem paperMultiScalarVector_common_radius_dot {n m : ℕ}
    (A : PaperMultiExponentDot n → ℝ) (B : PaperMultiTermDot n m → ℝ)
    (hA : paperMultiConvergentScalarDot A) (hB : paperMultiConvergentArrayDot B) :
    ∃ t : ℝ, 0<t ∧ t≤1 ∧
      Summable (fun u => |A u| *t^paperMultiTotalDegreeDot u) ∧
      Summable (fun k => |B k| *t^paperMultiTotalDegreeDot k.1) := by
  obtain ⟨r,hr,hsr⟩ := hA
  obtain ⟨s,hs,hss⟩ := hB
  let t := min 1 (min r s)
  have ht : 0<t := lt_min (by norm_num) (lt_min hr hs)
  have htr : t≤r := (min_le_right _ _).trans (min_le_left _ _)
  have hts : t≤s := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨t,ht,min_le_left _ _,?_,?_⟩
  · exact hsr.of_nonneg_of_le (fun _ => by positivity)
      (fun u => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le htr _) (abs_nonneg _))
  · exact hss.of_nonneg_of_le (fun _ => by positivity)
      (fun k => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hts _) (abs_nonneg _))

/-- The actual finite Cauchy scalar-vector product of two convergent
ordinary coefficient arrays is itself genuinely convergent. We use actual
standard ℓ¹ convolution, not a formal product completed adically. -/
theorem paperMultiCauchyCoeff_convergent_dot {n m : ℕ}
    (A : PaperMultiExponentDot n → ℝ) (B : PaperMultiTermDot n m → ℝ)
    (hA : paperMultiConvergentScalarDot A) (hB : paperMultiConvergentArrayDot B) :
    paperMultiConvergentArrayDot (paperMultiCauchyCoeffDot A B) := by
  obtain ⟨t,ht,htone,hAs,hBs⟩ := paperMultiScalarVector_common_radius_dot A B hA hB
  let w : PaperMultiExponentDot n := fun _ => 1
  have hw : ∀ i, 0<w i := fun _ => Nat.zero_lt_one
  have hE (u : PaperMultiExponentDot n) :
      paperMultiExponentWeightDot w u=paperMultiTotalDegreeDot u := by
    simp only [paperMultiExponentWeightDot,paperMultiTotalDegreeDot,w,one_mul]
  have hA' : Summable (fun u => |A u| *t^paperMultiExponentWeightDot w u) := by
    simpa only [hE] using hAs
  let a : PaperRealL1Dot (PaperMultiExponentDot n) := paperRealL1OfArrayDot
    (fun u => A u*t^paperMultiExponentWeightDot w u)
    (by simpa only [abs_mul,abs_of_pos (pow_pos ht _)] using hA')
  have hB' := paperMultiWeightedConvergent_of_radius_dot w hw B ht htone le_rfl hBs
  let b := paperMultiWeightVectorDot w t ht B hB'
  have ha (u : PaperMultiExponentDot n) : a u=A u*t^(0+paperMultiExponentWeightDot w u) := by
    change A u*t^paperMultiExponentWeightDot w u = A u*t^(0+paperMultiExponentWeightDot w u)
    rw [zero_add]
  have hb (k : PaperMultiTermDot n m) : b k=B k*t^paperMultiWeightedOrderDot w k / t^0 := by
    change B k*t^paperMultiWeightedOrderDot w k = B k*t^paperMultiWeightedOrderDot w k / t^0
    simp only [pow_zero,div_one]
  have he : paperMultiUnweightVectorDot w t (paperMultiL1ConvolutionDot a b) =
      paperMultiCauchyCoeffDot A B := by
    funext k
    unfold paperMultiUnweightVectorDot
    rw [paperMultiL1Convolution_weighted_coeff_dot w t ht 0 A B a b ha hb]
    unfold paperMultiCauchyCoeffDot
    field_simp [ne_of_gt (pow_pos ht (paperMultiWeightedOrderDot w k))]
  rw [← he]
  exact paperMultiUnweightVector_convergent_dot w t ht htone _

theorem paperMultiMonomial_add_dot {n : ℕ} (u v : PaperMultiExponentDot n)
    (x : Fin n → ℝ) :
    paperMultiMonomialDot (u+v) x = paperMultiMonomialDot u x * paperMultiMonomialDot v x := by
  simp only [paperMultiMonomialDot,Pi.add_apply,pow_add,Finset.prod_mul_distrib]

/-- The actual addition fiber of a pair of exponent vectors is equivalent to
the finite coordinatewise predecessor set of its sum. -/
noncomputable def paperMultiSumFiberEquivDot {n : ℕ} (k : PaperMultiExponentDot n) :
    {p : PaperMultiExponentDot n × PaperMultiExponentDot n // p.1+p.2=k} ≃
      paperMultiDownsetDot k where
  toFun p := ⟨p.1.1, (paperMultiDownset_mem_dot _ _).mpr (fun i => by
    have h := congrFun p.2 i
    change p.1.1 i+p.1.2 i=k i at h
    exact h ▸ Nat.le_add_right _ _)⟩
  invFun u := ⟨(u.1,k-u.1), by
    funext i
    exact Nat.add_sub_of_le ((paperMultiDownset_mem_dot _ _).mp u.2 i)⟩
  left_inv := by
    intro p
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · rfl
    funext i
    have h := congrFun p.2 i
    change p.1.1 i+p.1.2 i=k i at h
    change k i-p.1.1 i=p.1.2 i
    omega
  right_inv := by
    intro u
    apply Subtype.ext
    rfl

noncomputable def paperMultiSumFibersEquivDot (n : ℕ) :
    (Σ k : PaperMultiExponentDot n, paperMultiDownsetDot k) ≃
      PaperMultiExponentDot n × PaperMultiExponentDot n :=
  (Equiv.sigmaCongrRight (fun k => (paperMultiSumFiberEquivDot k).symm)).trans
    (Equiv.sigmaFiberEquiv (fun p : PaperMultiExponentDot n × PaperMultiExponentDot n => p.1+p.2))

theorem paperMultiSumFibersEquiv_apply_dot {n : ℕ}
    (k : PaperMultiExponentDot n) (u : paperMultiDownsetDot k) :
    paperMultiSumFibersEquivDot n ⟨k,u⟩ = (u.1,k-u.1) := rfl

/-- Actual absolutely convergent series multiplication and exact coefficient
reindexing on a common ball. The norm summability assumptions are just the
literal ordinary scalar and vector positive-radius array conditions. -/
theorem paperMultiCauchyCoeff_eval_onBall_dot {n m : ℕ}
    (A : PaperMultiExponentDot n → ℝ) (B : PaperMultiTermDot n m → ℝ)
    {r : ℝ}
    (hA : Summable (fun u => |A u| *r^paperMultiTotalDegreeDot u))
    (hB : Summable (fun k => |B k| *r^paperMultiTotalDegreeDot k.1))
    (x : Fin n → ℝ) (hx : ‖x‖≤r) :
    paperMultiVectorEvalDot (paperMultiCauchyCoeffDot A B) x =
      paperMultiScalarEvalDot A x • paperMultiVectorEvalDot B x := by
  classical
  funext j
  let fa (u : PaperMultiExponentDot n) := A u*paperMultiMonomialDot u x
  let fb (u : PaperMultiExponentDot n) := B (u,j)*paperMultiMonomialDot u x
  have ha : Summable (fun u => ‖fa u‖) := by
    simpa only [fa,Real.norm_eq_abs] using paperMultiScalarEval_summable_dot A hA x hx
  have hBj : Summable (fun u : PaperMultiExponentDot n => |B (u,j)| *r^paperMultiTotalDegreeDot u) :=
    hB.comp_injective (i := fun u : PaperMultiExponentDot n => (u,j))
      (fun _ _ h => congrArg Prod.fst h)
  have hb : Summable (fun u => ‖fb u‖) := by
    simpa only [fb,Real.norm_eq_abs] using
      paperMultiScalarEval_summable_dot (fun u => B (u,j)) hBj x hx
  have hPair : HasSum (fun p : PaperMultiExponentDot n × PaperMultiExponentDot n =>
      fa p.1*fb p.2) ((∑' u, fa u)*(∑' v, fb v)) := by
    rw [tsum_mul_tsum_of_summable_norm ha hb]
    exact (summable_mul_of_summable_norm ha hb).hasSum
  have hσ' := (paperMultiSumFibersEquivDot n).hasSum_iff.mpr hPair
  have hσ : HasSum (fun p : Σ k : PaperMultiExponentDot n, paperMultiDownsetDot k =>
      fa p.2.1*fb (p.1-p.2.1)) ((∑' u, fa u)*(∑' v, fb v)) := hσ'
  have hFiber (k : PaperMultiExponentDot n) :
      HasSum (fun u : paperMultiDownsetDot k => fa u.1*fb (k-u.1))
        (paperMultiCauchyCoeffDot A B (k,j)*paperMultiMonomialDot k x) := by
    have hfs : (∑ u : paperMultiDownsetDot k, fa u.1*fb (k-u.1)) =
        paperMultiCauchyCoeffDot A B (k,j)*paperMultiMonomialDot k x := by
      unfold paperMultiCauchyCoeffDot
      rw [Finset.sum_mul]
      rw [Finset.sum_coe_sort (s := paperMultiDownsetDot k) (f := fun u => fa u * fb (k-u))]
      apply Finset.sum_congr rfl
      intro u hu
      have hle := (paperMultiDownset_mem_dot _ _).mp hu
      have hadd : u+(k-u)=k := by
        funext i
        exact Nat.add_sub_of_le (hle i)
      have hmon : paperMultiMonomialDot u x*paperMultiMonomialDot (k-u) x =
          paperMultiMonomialDot k x := by rw [←paperMultiMonomial_add_dot,hadd]
      change (A u*paperMultiMonomialDot u x)*(B (k-u,j)*paperMultiMonomialDot (k-u) x) =
        A u*B (k-u,j)*paperMultiMonomialDot k x
      rw [← hmon]
      ring
    exact hfs ▸ hasSum_fintype _
  have hAll := hσ.sigma hFiber
  change (∑' k, paperMultiCauchyCoeffDot A B (k,j)*paperMultiMonomialDot k x) =
    (∑' u, fa u)*(∑' u, fb u)
  exact hAll.tsum_eq

theorem paperMultiCauchyCoeff_eval_germ_dot {n m : ℕ}
    (A : PaperMultiExponentDot n → ℝ) (B : PaperMultiTermDot n m → ℝ)
    (hA : paperMultiConvergentScalarDot A) (hB : paperMultiConvergentArrayDot B) :
    paperMultiVectorEvalDot (paperMultiCauchyCoeffDot A B) =ᶠ[𝓝 0]
      (fun x => paperMultiScalarEvalDot A x • paperMultiVectorEvalDot B x) := by
  obtain ⟨t,ht,_,hAs,hBs⟩ := paperMultiScalarVector_common_radius_dot A B hA hB
  filter_upwards [Metric.ball_mem_nhds (0:(Fin n→ℝ)) ht] with x hx
  exact paperMultiCauchyCoeff_eval_onBall_dot A B hAs hBs x
    (le_of_lt (by simpa only [Metric.mem_ball,dist_zero_right] using hx))

noncomputable def paperMultiScalarCauchyDot {n : ℕ}
    (A B : PaperMultiExponentDot n → ℝ) (k : PaperMultiExponentDot n) : ℝ :=
  ∑ u ∈ paperMultiDownsetDot k, A u*B (k-u)

theorem paperMultiScalarCauchy_convergent_dot {n : ℕ}
    (A B : PaperMultiExponentDot n → ℝ)
    (hA : paperMultiConvergentScalarDot A) (hB : paperMultiConvergentScalarDot B) :
    paperMultiConvergentScalarDot (paperMultiScalarCauchyDot A B) := by
  let B' (k : PaperMultiTermDot n 1) := B k.1
  have hB' : paperMultiConvergentArrayDot B' :=
    paperMultiConvergentArray_of_components_dot B' (fun _ => hB)
  exact paperMultiConvergentScalar_of_component_dot
    (paperMultiCauchyCoeffDot A B') (paperMultiCauchyCoeff_convergent_dot A B' hA hB') 0

theorem paperMultiScalarCauchy_eval_germ_dot {n : ℕ}
    (A B : PaperMultiExponentDot n → ℝ)
    (hA : paperMultiConvergentScalarDot A) (hB : paperMultiConvergentScalarDot B) :
    paperMultiScalarEvalDot (paperMultiScalarCauchyDot A B) =ᶠ[𝓝 0]
      (fun x => paperMultiScalarEvalDot A x * paperMultiScalarEvalDot B x) := by
  let B' (k : PaperMultiTermDot n 1) := B k.1
  have hB' : paperMultiConvergentArrayDot B' :=
    paperMultiConvergentArray_of_components_dot B' (fun _ => hB)
  exact (paperMultiCauchyCoeff_eval_germ_dot A B' hA hB').mono
    (fun x hx => congrFun hx (0:Fin 1))

#print axioms paperMultiScalarVector_common_radius_dot
#print axioms paperMultiCauchyCoeff_convergent_dot
#print axioms paperMultiMonomial_add_dot
#print axioms paperMultiSumFibersEquiv_apply_dot
#print axioms paperMultiCauchyCoeff_eval_onBall_dot
#print axioms paperMultiCauchyCoeff_eval_germ_dot
#print axioms paperMultiScalarCauchy_convergent_dot
#print axioms paperMultiScalarCauchy_eval_germ_dot

end Wigner.SupplementPV.AnalyticGerms
