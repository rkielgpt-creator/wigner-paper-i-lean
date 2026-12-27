module
public import WignerSupplementMultivariateConvergentCoefficientDivisionDot
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.ConvergenceRadius
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace Wigner.SupplementPV.AnalyticGerms

open scoped BigOperators ENNReal NNReal Classical

/-- The finite set of all multidegrees of a given total degree. -/
noncomputable def paperMultiDegreeSliceDot (n d : ℕ) : Finset (PaperMultiExponentDot n) := by
  classical
  exact (Fintype.piFinset (fun _ : Fin n => Finset.range (d+1))).filter
    (fun a => paperMultiTotalDegreeDot a=d)

theorem paperMultiDegreeSlice_mem_dot {n d : ℕ} (a : PaperMultiExponentDot n) :
    a ∈ paperMultiDegreeSliceDot n d ↔ paperMultiTotalDegreeDot a=d := by
  classical
  simp only [paperMultiDegreeSliceDot, Finset.mem_filter, Fintype.mem_piFinset,
    Finset.mem_range, Nat.lt_succ_iff]
  exact ⟨And.right, fun h => ⟨fun i => h ▸ paperMultiCoord_le_degree_dot a i, h⟩⟩

/-- The genuine discrete reindexing of all multi-indices by the finite
homogeneous slices (no infinite sum is replaced by a finite one). -/
noncomputable def paperMultiDegreeEquivDot (n : ℕ) :
    (Σ d : ℕ, paperMultiDegreeSliceDot n d) ≃ PaperMultiExponentDot n where
  toFun p := p.2.1
  invFun a := ⟨paperMultiTotalDegreeDot a, ⟨a, (paperMultiDegreeSlice_mem_dot a).mpr rfl⟩⟩
  left_inv := by
    rintro ⟨d,⟨a,ha⟩⟩
    have hd : paperMultiTotalDegreeDot a = d := (paperMultiDegreeSlice_mem_dot a).mp ha
    subst d
    rfl
  right_inv := by intro a; rfl

def paperMultiMonomialDot {n : ℕ} (a : PaperMultiExponentDot n) (x : Fin n → ℝ) : ℝ :=
  ∏ i, (x i) ^ (a i)

/-- A literal list of coordinate slots for the α-monomial of degree d. -/
noncomputable def paperMultiDegreeSlotsDot {n : ℕ} (a : PaperMultiExponentDot n)
    (d : ℕ) (h : paperMultiTotalDegreeDot a=d) :
    Fin d ≃ (Σ i : Fin n, Fin (a i)) :=
  (Fintype.equivFinOfCardEq
    (show Fintype.card (Σ i : Fin n, Fin (a i)) = d from by
      simpa only [Fintype.card_sigma, Fintype.card_fin, paperMultiTotalDegreeDot] using h)).symm

/-- The continuous multilinear monomial representative. Symmetrization is
unnecessary in Mathlib's definition of an analytic power series. -/
noncomputable def paperMultiMonomialMapDot {n : ℕ} (a : PaperMultiExponentDot n)
    (d : ℕ) (h : paperMultiTotalDegreeDot a=d) :
    ContinuousMultilinearMap ℝ (fun _ : Fin d => Fin n → ℝ) ℝ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin d) ℝ).compContinuousLinearMap
    (fun j => (ContinuousLinearMap.proj (paperMultiDegreeSlotsDot a d h j).1 :
      (Fin n → ℝ) →L[ℝ] ℝ))

theorem paperMultiMonomialMap_apply_diag_dot {n : ℕ} (a : PaperMultiExponentDot n)
    (d : ℕ) (h : paperMultiTotalDegreeDot a=d) (x : Fin n → ℝ) :
    paperMultiMonomialMapDot a d h (fun _ => x) = paperMultiMonomialDot a x := by
  rw [paperMultiMonomialMapDot, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply]
  change (∏ j : Fin d, x (paperMultiDegreeSlotsDot a d h j).1) = _
  calc
    (∏ j : Fin d, x (paperMultiDegreeSlotsDot a d h j).1) =
        ∏ j : (Σ i : Fin n, Fin (a i)), x j.1 :=
      Fintype.prod_equiv (paperMultiDegreeSlotsDot a d h) _ _ (fun _ => rfl)
    _ = ∏ i : Fin n, ∏ _ : Fin (a i), x i := Fintype.prod_sigma _
    _ = paperMultiMonomialDot a x := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, paperMultiMonomialDot]

theorem paperMultiMonomialMap_norm_le_dot {n : ℕ} (a : PaperMultiExponentDot n)
    (d : ℕ) (h : paperMultiTotalDegreeDot a=d) :
    ‖paperMultiMonomialMapDot a d h‖ ≤ 1 := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by norm_num)
  intro x
  rw [paperMultiMonomialMapDot, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply, norm_prod, one_mul]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun j _ => norm_le_pi_norm (x j) (paperMultiDegreeSlotsDot a d h j).1)

theorem paperMultiMonomial_abs_le_radius_dot {n : ℕ} (a : PaperMultiExponentDot n)
    (x : Fin n → ℝ) {r : ℝ} (hx : ‖x‖ ≤ r) :
    |paperMultiMonomialDot a x| ≤ r^paperMultiTotalDegreeDot a := by
  let d := paperMultiTotalDegreeDot a
  let P := paperMultiMonomialMapDot a d rfl
  have hP : ‖P‖ ≤ 1 := paperMultiMonomialMap_norm_le_dot a d rfl
  have he : P (fun _ : Fin d => x) = paperMultiMonomialDot a x :=
    paperMultiMonomialMap_apply_diag_dot a d rfl x
  rw [← he, ← Real.norm_eq_abs]
  calc
    ‖P (fun _ : Fin d => x)‖ ≤ ‖P‖ * ∏ _ : Fin d, ‖x‖ := P.le_opNorm _
    _ ≤ 1 * ∏ _ : Fin d, ‖x‖ :=
      mul_le_mul_of_nonneg_right hP (by positivity)
    _ = ‖x‖^d := by simp only [one_mul,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    _ ≤ r^d := pow_le_pow_left₀ (norm_nonneg _) hx _

/-- The actual scalar evaluation of the multivariate power series. Its
convergence will be proved on a whole common positive ball. -/
noncomputable def paperMultiScalarEvalDot {n : ℕ}
    (a : PaperMultiExponentDot n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑' u, a u * paperMultiMonomialDot u x

theorem paperMultiScalarEval_summable_dot {n : ℕ}
    (a : PaperMultiExponentDot n → ℝ) {r : ℝ}
    (ha : Summable (fun u => |a u| *r^paperMultiTotalDegreeDot u))
    (x : Fin n → ℝ) (hx : ‖x‖ ≤ r) :
    Summable (fun u => |a u*paperMultiMonomialDot u x|) := by
  refine ha.of_nonneg_of_le (fun _ => abs_nonneg _) (fun u => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (paperMultiMonomial_abs_le_radius_dot u x hx)
    (abs_nonneg _)

noncomputable def paperMultiScalarFormalSeriesDot {n : ℕ}
    (a : PaperMultiExponentDot n → ℝ) : FormalMultilinearSeries ℝ (Fin n → ℝ) ℝ :=
  fun d => ∑ u : paperMultiDegreeSliceDot n d, a u.1 •
    paperMultiMonomialMapDot u.1 d ((paperMultiDegreeSlice_mem_dot u.1).mp u.2)

theorem paperMultiScalarFormalSeries_norm_dot {n : ℕ}
    (a : PaperMultiExponentDot n → ℝ) (d : ℕ) :
    ‖paperMultiScalarFormalSeriesDot a d‖ ≤ ∑ u : paperMultiDegreeSliceDot n d, |a u.1| := by
  classical
  unfold paperMultiScalarFormalSeriesDot
  calc
    ‖∑ u : paperMultiDegreeSliceDot n d, a u.1 •
        paperMultiMonomialMapDot u.1 d ((paperMultiDegreeSlice_mem_dot u.1).mp u.2)‖ ≤
      ∑ u : paperMultiDegreeSliceDot n d, ‖a u.1 •
        paperMultiMonomialMapDot u.1 d ((paperMultiDegreeSlice_mem_dot u.1).mp u.2)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ u : paperMultiDegreeSliceDot n d, |a u.1| := by
      apply Finset.sum_le_sum
      intro u _
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (paperMultiMonomialMap_norm_le_dot _ _ _)

theorem paperMultiScalarFormalSeries_diag_dot {n : ℕ}
    (a : PaperMultiExponentDot n → ℝ) (d : ℕ) (x : Fin n → ℝ) :
    paperMultiScalarFormalSeriesDot a d (fun _ => x) =
      ∑ u : paperMultiDegreeSliceDot n d, a u.1 * paperMultiMonomialDot u.1 x := by
  classical
  simp only [paperMultiScalarFormalSeriesDot, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, paperMultiMonomialMap_apply_diag_dot]

theorem paperMultiScalarFormalSeries_radius_dot {n : ℕ}
    (a : PaperMultiExponentDot n → ℝ) (r : ℝ≥0)
    (ha : Summable (fun u => |a u| *(r:ℝ)^paperMultiTotalDegreeDot u)) :
    (r:ℝ≥0∞) ≤ (paperMultiScalarFormalSeriesDot a).radius := by
  have hσ : Summable (fun p : Σ d : ℕ, paperMultiDegreeSliceDot n d =>
      |a p.2.1| *(r:ℝ)^paperMultiTotalDegreeDot p.2.1) :=
    (paperMultiDegreeEquivDot n).summable_iff.mpr ha
  have hmaj : Summable (fun d : ℕ =>
      (∑ u : paperMultiDegreeSliceDot n d, |a u.1|)*(r:ℝ)^d) := by
    convert hσ.sigma using 1
    funext d
    rw [tsum_fintype, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro u _
    rw [(paperMultiDegreeSlice_mem_dot u.1).mp u.2]
  exact (paperMultiScalarFormalSeriesDot a).le_radius_of_summable
    (hmaj.of_nonneg_of_le (fun _ => by positivity)
      (fun d => mul_le_mul_of_nonneg_right (paperMultiScalarFormalSeries_norm_dot a d)
        (pow_nonneg r.coe_nonneg _)))

/-- The analytic function is represented by the actual positively convergent
multivariable coefficient series, with a shared ball and its true values. -/
theorem paperMultiScalarEval_hasFPowerSeriesOnBall_dot {n : ℕ}
    (a : PaperMultiExponentDot n → ℝ) (r : ℝ≥0) (hr : 0 < r)
    (ha : Summable (fun u => |a u| *(r:ℝ)^paperMultiTotalDegreeDot u)) :
    HasFPowerSeriesOnBall (paperMultiScalarEvalDot a) (paperMultiScalarFormalSeriesDot a)
      0 (r:ℝ≥0∞) := by
  refine ⟨paperMultiScalarFormalSeries_radius_dot a r ha, by exact_mod_cast hr, ?_⟩
  intro y hy
  have hyr : ‖y‖ < (r:ℝ) := NNReal.coe_lt_coe.mpr
    (ENNReal.coe_lt_coe.mp (mem_eball_zero_iff.mp hy))
  have hAbs := paperMultiScalarEval_summable_dot a ha y hyr.le
  have hSum : Summable (fun u => a u*paperMultiMonomialDot u y) :=
    Summable.of_norm (by simpa only [Real.norm_eq_abs] using hAbs)
  have hσ : HasSum (fun p : Σ d : ℕ, paperMultiDegreeSliceDot n d =>
      a p.2.1 * paperMultiMonomialDot p.2.1 y) (paperMultiScalarEvalDot a y) :=
    (paperMultiDegreeEquivDot n).hasSum_iff.mpr hSum.hasSum
  have hdeg : HasSum (fun d : ℕ =>
      ∑ u : paperMultiDegreeSliceDot n d, a u.1*paperMultiMonomialDot u.1 y)
      (paperMultiScalarEvalDot a y) :=
    hσ.sigma (fun d => hasSum_fintype _)
  simpa only [paperMultiScalarFormalSeries_diag_dot,zero_add] using hdeg

theorem paperMultiScalarEval_analyticAt_dot {n : ℕ}
    (a : PaperMultiExponentDot n → ℝ) (ha : paperMultiConvergentScalarDot a) :
    AnalyticAt ℝ (paperMultiScalarEvalDot a) 0 := by
  obtain ⟨r, hr, hS⟩ := ha
  let R : ℝ≥0 := ⟨r, hr.le⟩
  have hR : 0 < R := hr
  exact (paperMultiScalarEval_hasFPowerSeriesOnBall_dot a R hR hS).analyticAt

noncomputable def paperMultiVectorEvalDot {n m : ℕ}
    (a : PaperMultiTermDot n m → ℝ) (x : Fin n → ℝ) : Fin m → ℝ :=
  fun j => paperMultiScalarEvalDot (fun u => a (u,j)) x

theorem paperMultiVectorEval_analyticAt_dot {n m : ℕ}
    (a : PaperMultiTermDot n m → ℝ) (ha : paperMultiConvergentArrayDot a) :
    AnalyticAt ℝ (paperMultiVectorEvalDot a) 0 := by
  obtain ⟨r,hr,hS⟩ := ha
  refine AnalyticAt.pi fun j => ?_
  apply paperMultiScalarEval_analyticAt_dot
  refine ⟨r,hr,?_⟩
  exact hS.comp_injective (i := fun u : PaperMultiExponentDot n => (u,j))
    (fun _ _ h => congrArg Prod.fst h)

#print axioms paperMultiDegreeSlice_mem_dot
#print axioms paperMultiMonomialMap_apply_diag_dot
#print axioms paperMultiMonomialMap_norm_le_dot
#print axioms paperMultiMonomial_abs_le_radius_dot
#print axioms paperMultiScalarEval_summable_dot
#print axioms paperMultiScalarFormalSeries_norm_dot
#print axioms paperMultiScalarFormalSeries_diag_dot
#print axioms paperMultiScalarFormalSeries_radius_dot
#print axioms paperMultiScalarEval_hasFPowerSeriesOnBall_dot
#print axioms paperMultiScalarEval_analyticAt_dot
#print axioms paperMultiVectorEval_analyticAt_dot

end Wigner.SupplementPV.AnalyticGerms
