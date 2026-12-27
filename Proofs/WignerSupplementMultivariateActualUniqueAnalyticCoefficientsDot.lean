module
public import WignerSupplementMultivariateActualAnalyticCoefficientExtractionDot
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Order.Filter.Finite

@[expose] public section

namespace Wigner.SupplementPV.AnalyticGerms

open Filter
open scoped BigOperators ENNReal NNReal Classical Topology

/-- Finite ordinary exponents are identified with literal multivariate
polynomial exponents to use actual polynomial evaluation uniqueness. -/
noncomputable def paperMultiExponentFinsuppDot {n : ℕ}
    (a : PaperMultiExponentDot n) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm a

theorem paperMultiExponentFinsupp_injective_dot (n : ℕ) :
    Function.Injective (@paperMultiExponentFinsuppDot n) :=
  Finsupp.equivFunOnFinite.symm.injective

noncomputable def paperMultiSlicePolynomialDot {n : ℕ}
    (a : PaperMultiExponentDot n → ℝ) (d : ℕ) : MvPolynomial (Fin n) ℝ :=
  ∑ u : paperMultiDegreeSliceDot n d, MvPolynomial.monomial
    (paperMultiExponentFinsuppDot u.1) (a u.1)

theorem paperMultiSlicePolynomial_eval_dot {n : ℕ}
    (a : PaperMultiExponentDot n → ℝ) (d : ℕ) (x : Fin n → ℝ) :
    MvPolynomial.eval x (paperMultiSlicePolynomialDot a d) =
      ∑ u : paperMultiDegreeSliceDot n d, a u.1*paperMultiMonomialDot u.1 x := by
  classical
  rw [paperMultiSlicePolynomialDot,map_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

theorem paperMultiSlicePolynomial_coeff_dot {n : ℕ}
    (a : PaperMultiExponentDot n → ℝ) (d : ℕ) (u : PaperMultiExponentDot n)
    (hu : paperMultiTotalDegreeDot u=d) :
    (paperMultiSlicePolynomialDot a d).coeff (paperMultiExponentFinsuppDot u) = a u := by
  classical
  let u' : paperMultiDegreeSliceDot n d := ⟨u,(paperMultiDegreeSlice_mem_dot u).mpr hu⟩
  rw [paperMultiSlicePolynomialDot,MvPolynomial.coeff_sum,Finset.sum_eq_single u']
  · simp [u',MvPolynomial.coeff_monomial]
  · intro v _ hv
    have hne : paperMultiExponentFinsuppDot u ≠ paperMultiExponentFinsuppDot v.1 :=
      fun h => hv (Subtype.ext ((paperMultiExponentFinsupp_injective_dot n) h).symm)
    rw [MvPolynomial.coeff_monomial,ite_eq_right hne]
  · simp

/-- Actual germ uniqueness in one variable applied to every ray, followed
by actual polynomial coefficient uniqueness of every total-degree slice.
This does not rely on uniqueness of nonsymmetric multivariate multilinear
representatives, which is false. -/
theorem paperMultiScalarEval_germ_injective_dot {n : ℕ}
    (a b : PaperMultiExponentDot n → ℝ)
    (ha : paperMultiConvergentScalarDot a) (hb : paperMultiConvergentScalarDot b)
    (he : paperMultiScalarEvalDot a =ᶠ[𝓝 0] paperMultiScalarEvalDot b) :
    a=b := by
  classical
  obtain ⟨r,hr,hsa⟩ := ha
  obtain ⟨s,hs,hsb⟩ := hb
  let R : ℝ≥0 := ⟨r,hr.le⟩
  let S : ℝ≥0 := ⟨s,hs.le⟩
  have hPa := (paperMultiScalarEval_hasFPowerSeriesOnBall_dot a R
    (show 0<R from hr) hsa).hasFPowerSeriesAt
  have hPb := (paperMultiScalarEval_hasFPowerSeriesOnBall_dot b S
    (show 0<S from hs) hsb).hasFPowerSeriesAt
  have hHom (d : ℕ) (x : Fin n → ℝ) :
      (∑ u : paperMultiDegreeSliceDot n d, a u.1*paperMultiMonomialDot u.1 x) =
      ∑ u : paperMultiDegreeSliceDot n d, b u.1*paperMultiMonomialDot u.1 x := by
    let L : ℝ →L[ℝ] (Fin n → ℝ) := ContinuousLinearMap.toSpanSingleton ℝ x
    have hPa' : HasFPowerSeriesAt (paperMultiScalarEvalDot a)
        (paperMultiScalarFormalSeriesDot a) (L 0) := by
      simpa only [map_zero] using hPa
    have hPb' : HasFPowerSeriesAt (paperMultiScalarEvalDot b)
        (paperMultiScalarFormalSeriesDot b) (L 0) := by
      simpa only [map_zero] using hPb
    have hA : HasFPowerSeriesAt (paperMultiScalarEvalDot a ∘ L)
        ((paperMultiScalarFormalSeriesDot a).compContinuousLinearMap L) 0 :=
      hPa'.compContinuousLinearMap
    have hB : HasFPowerSeriesAt (paperMultiScalarEvalDot b ∘ L)
        ((paperMultiScalarFormalSeriesDot b).compContinuousLinearMap L) 0 :=
      hPb'.compContinuousLinearMap
    have hL : Tendsto L (𝓝 (0:ℝ)) (𝓝 (0 : Fin n → ℝ)) := by
      have hcont : ContinuousAt L (0:ℝ) := L.continuous.continuousAt
      simpa only [ContinuousAt,map_zero] using hcont
    have heLine : (paperMultiScalarEvalDot a ∘ L) =ᶠ[𝓝 (0:ℝ)]
        (paperMultiScalarEvalDot b ∘ L) := he.comp_tendsto hL
    have hEq := HasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually hA hB heLine
    have hd := congrArg (fun P : FormalMultilinearSeries ℝ ℝ ℝ => P d (fun _ => 1)) hEq
    change paperMultiScalarFormalSeriesDot a d (fun _ => L 1) =
      paperMultiScalarFormalSeriesDot b d (fun _ => L 1) at hd
    have hL1 : L 1=x := by simp [L,ContinuousLinearMap.toSpanSingleton_apply]
    rw [hL1,paperMultiScalarFormalSeries_diag_dot,paperMultiScalarFormalSeries_diag_dot] at hd
    exact hd
  have hp (d : ℕ) : paperMultiSlicePolynomialDot a d = paperMultiSlicePolynomialDot b d :=
    MvPolynomial.funext (fun x => by
      rw [paperMultiSlicePolynomial_eval_dot,paperMultiSlicePolynomial_eval_dot]
      exact hHom d x)
  funext u
  let d := paperMultiTotalDegreeDot u
  have h := congrArg (fun P : MvPolynomial (Fin n) ℝ => P.coeff (paperMultiExponentFinsuppDot u)) (hp d)
  rw [paperMultiSlicePolynomial_coeff_dot a d u rfl,paperMultiSlicePolynomial_coeff_dot b d u rfl] at h
  exact h

theorem paperMultiConvergentScalar_of_component_dot {n m : ℕ}
    (a : PaperMultiTermDot n m → ℝ) (ha : paperMultiConvergentArrayDot a) (j : Fin m) :
    paperMultiConvergentScalarDot (fun u => a (u,j)) := by
  obtain ⟨r,hr,hS⟩ := ha
  exact ⟨r,hr,hS.comp_injective
    (i := fun u : PaperMultiExponentDot n => (u,j)) (fun _ _ h => congrArg Prod.fst h)⟩

/-- Nonnegative σ-series summability in the general (not necessarily
finite-fiber) case, using actual ℝ≥0 series. -/
theorem paperRealNonnegativeSigma_summable_general_dot {I : Type*} {J : I → Type*}
    (a : (Σ i, J i) → ℝ) (ha : ∀ k, 0 ≤ a k)
    (hFib : ∀ i, Summable (fun j : J i => a ⟨i,j⟩))
    (hOuter : Summable (fun i => ∑' j : J i, a ⟨i,j⟩)) : Summable a := by
  let b : (Σ i, J i) → ℝ≥0 := fun k => ⟨a k,ha k⟩
  have hb : Summable b := by
    apply NNReal.summable_sigma.mpr
    refine ⟨fun i => NNReal.summable_coe.mp (hFib i), ?_⟩
    apply NNReal.summable_coe.mp
    convert hOuter using 1
    funext i
    rw [NNReal.coe_tsum]
    rfl
  exact NNReal.summable_coe.mpr hb

theorem paperMultiConvergentArray_of_components_dot {n m : ℕ}
    (a : PaperMultiTermDot n m → ℝ)
    (ha : ∀ j : Fin m, paperMultiConvergentScalarDot (fun u => a (u,j))) :
    paperMultiConvergentArrayDot a := by
  classical
  let r (j : Fin m) : ℝ := Classical.choose (ha j)
  have hr (j : Fin m) : 0 < r j := (Classical.choose_spec (ha j)).1
  have hS (j : Fin m) : Summable (fun u => |a (u,j)| * r j^paperMultiTotalDegreeDot u) :=
    (Classical.choose_spec (ha j)).2
  let T : Finset ℝ := insert 1 (Finset.univ.image r)
  have hT : T.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  let t := T.min' hT
  have ht : 0<t := by
    have hm : t ∈ T := Finset.min'_mem T hT
    rcases Finset.mem_insert.mp hm with he | he
    · rw [he]
      norm_num
    · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp he
      exact hj ▸ hr j
  have htr (j : Fin m) : t ≤ r j := Finset.min'_le T _
    (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j,Finset.mem_univ j,rfl⟩))
  have htS (j : Fin m) : Summable (fun u : PaperMultiExponentDot n =>
      |a (u,j)| *t^paperMultiTotalDegreeDot u) :=
    (hS j).of_nonneg_of_le (fun _ => by positivity)
      (fun u => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le (htr j) _) (abs_nonneg _))
  have hσ : Summable (fun p : Σ _ : Fin m, PaperMultiExponentDot n =>
      |a (p.2,p.1)| *t^paperMultiTotalDegreeDot p.2) :=
    paperRealNonnegativeSigma_summable_general_dot _ (fun _ => by positivity) htS
      ((hasSum_fintype _).summable)
  let e : (Σ _ : Fin m, PaperMultiExponentDot n) ≃ PaperMultiTermDot n m :=
    (Equiv.sigmaEquivProd (Fin m) (PaperMultiExponentDot n)).trans (Equiv.prodComm _ _)
  exact ⟨t,ht,e.summable_iff.mp hσ⟩

/-- Genuine finite-dimensional vector analytic germ extraction. All actual
components share a positive ordinary coefficient radius by finite choice. -/
theorem paperMultiAnalyticAt_vector_coeff_exists_dot {n m : ℕ}
    (f : (Fin n → ℝ) → (Fin m → ℝ)) (hf : AnalyticAt ℝ f 0) :
    ∃ a : PaperMultiTermDot n m → ℝ,
      paperMultiConvergentArrayDot a ∧ f =ᶠ[𝓝 0] paperMultiVectorEvalDot a := by
  classical
  have hScalar (j : Fin m) : AnalyticAt ℝ (fun x => f x j) 0 :=
    ((ContinuousLinearMap.proj j : (Fin m→ℝ) →L[ℝ] ℝ).analyticAt (f 0)).comp hf
  have hExist (j : Fin m) := paperMultiAnalyticAt_scalar_coeff_exists_dot
    (fun x => f x j) (hScalar j)
  let a (j : Fin m) := Classical.choose (hExist j)
  have hA (j : Fin m) := Classical.choose_spec (hExist j)
  let b (u : PaperMultiTermDot n m) := a u.2 u.1
  have hEq : ∀ᶠ x in 𝓝 (0:(Fin n→ℝ)), ∀ j : Fin m,
      f x j = paperMultiScalarEvalDot (a j) x :=
    Filter.eventually_all.mpr (fun j => (hA j).2)
  refine ⟨b,paperMultiConvergentArray_of_components_dot b (fun j => (hA j).1),?_⟩
  exact hEq.mono (fun x hx => funext hx)

theorem paperMultiVectorEval_germ_injective_dot {n m : ℕ}
    (a b : PaperMultiTermDot n m → ℝ)
    (ha : paperMultiConvergentArrayDot a) (hb : paperMultiConvergentArrayDot b)
    (he : paperMultiVectorEvalDot a =ᶠ[𝓝 0] paperMultiVectorEvalDot b) :
    a=b := by
  funext k
  have h := paperMultiScalarEval_germ_injective_dot
    (fun u => a (u,k.2)) (fun u => b (u,k.2))
    (paperMultiConvergentScalar_of_component_dot a ha k.2)
    (paperMultiConvergentScalar_of_component_dot b hb k.2)
    (he.mono (fun x hx => congrFun hx k.2))
  exact congrFun h k.1

#print axioms paperMultiExponentFinsupp_injective_dot
#print axioms paperMultiSlicePolynomial_eval_dot
#print axioms paperMultiSlicePolynomial_coeff_dot
#print axioms paperMultiScalarEval_germ_injective_dot
#print axioms paperMultiConvergentScalar_of_component_dot
#print axioms paperRealNonnegativeSigma_summable_general_dot
#print axioms paperMultiConvergentArray_of_components_dot
#print axioms paperMultiAnalyticAt_vector_coeff_exists_dot
#print axioms paperMultiVectorEval_germ_injective_dot

end Wigner.SupplementPV.AnalyticGerms
