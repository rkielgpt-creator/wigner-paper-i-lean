module
public import WignerSupplementMultivariateActualAnalyticGermGenerationDot
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section

namespace Wigner.SupplementPV.AnalyticGerms

open Filter
open scoped BigOperators ENNReal NNReal Topology Classical

noncomputable def paperMultiTimeParameterEquivDot (s n : ℕ) :
    (Σ _ : PaperMultiExponentDot s, PaperMultiExponentDot n) ≃ PaperMultiExponentDot (s+n) where
  toFun p := paperMultiJoinExpDot p.1 p.2
  invFun u := ⟨paperMultiTimeExpDot u,paperMultiParameterExpDot u⟩
  left_inv := by
    rintro ⟨a,b⟩
    simp only [paperMultiTimeExp_join_dot,paperMultiParameterExp_join_dot]
  right_inv := paperMultiJoin_split_dot

theorem paperMultiAppendPoint_norm_le_dot {s n : ℕ} (x : Fin s→ℝ) (y : Fin n→ℝ)
    (r : ℝ) (hr : 0≤r) (hx : ‖x‖≤r) (hy : ‖y‖≤r) :
    ‖Fin.append x y‖≤r := by
  apply (pi_norm_le_iff_of_nonneg hr).2
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    exact (pi_norm_le_iff_of_nonneg hr).1 hx j
  · rw [Fin.append_right]
    exact (pi_norm_le_iff_of_nonneg hr).1 hy j

theorem paperMultiAppendPoint_norm_lt_dot {s n : ℕ} (x : Fin s→ℝ) (y : Fin n→ℝ)
    (r : ℝ) (hr : 0<r) (hx : ‖x‖<r) (hy : ‖y‖<r) :
    ‖Fin.append x y‖<r := by
  apply (pi_norm_lt_iff hr).2
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    exact (pi_norm_lt_iff hr).1 hx j
  · rw [Fin.append_right]
    exact (pi_norm_lt_iff hr).1 hy j

theorem paperMultiJoin_monomial_append_dot {s n : ℕ} (a : PaperMultiExponentDot s)
    (b : PaperMultiExponentDot n) (x : Fin s→ℝ) (y : Fin n→ℝ) :
    paperMultiMonomialDot (paperMultiJoinExpDot a b) (Fin.append x y)=
      paperMultiMonomialDot a x*paperMultiMonomialDot b y := by
  rw [paperMultiMonomial_join_dot]
  have hx : paperMultiTimePointDot (Fin.append x y)=x := funext (Fin.append_left x y)
  have hy : paperMultiParameterPointDot (Fin.append x y)=y := funext (Fin.append_right x y)
  rw [hx,hy]

/-- True absolute joint series regrouped across all time multi-degrees,
at every pair of points in one and the same positive-radius product ball. -/
theorem paperMultiTimeSlices_hasSum_dot {s n m : ℕ} (f : PaperMultiTermDot (s+n) m→ℝ)
    (r : ℝ) (hr : 0<r)
    (hS : Summable (fun k => |f k| *r^paperMultiTotalDegreeDot k.1))
    (x : Fin s→ℝ) (y : Fin n→ℝ) (hx : ‖x‖≤r) (hy : ‖y‖≤r) (j : Fin m) :
    HasSum (fun a : PaperMultiExponentDot s => paperMultiMonomialDot a x*
      paperMultiVectorEvalDot (paperMultiTimeSliceArrayDot a f) y j)
      (paperMultiVectorEvalDot f (Fin.append x y) j) := by
  let F (u : PaperMultiExponentDot (s+n)) :=
    f (u,j)*paperMultiMonomialDot u (Fin.append x y)
  have hSj : Summable (fun u : PaperMultiExponentDot (s+n) =>
      |f (u,j)| *r^paperMultiTotalDegreeDot u) :=
    hS.comp_injective (i:=fun u : PaperMultiExponentDot (s+n) => (u,j))
      (fun _ _ h => congrArg Prod.fst h)
  have hF : Summable F := Summable.of_norm (by
    simpa only [F,Real.norm_eq_abs] using paperMultiScalarEval_summable_dot
      (fun u => f (u,j)) hSj (Fin.append x y) (paperMultiAppendPoint_norm_le_dot x y r hr.le hx hy))
  have hAll : HasSum (fun p : Σ a : PaperMultiExponentDot s,PaperMultiExponentDot n =>
      F (paperMultiJoinExpDot p.1 p.2)) (paperMultiVectorEvalDot f (Fin.append x y) j) :=
    (paperMultiTimeParameterEquivDot s n).hasSum_iff.mpr hF.hasSum
  have hFiber (a : PaperMultiExponentDot s) : HasSum
      (fun b : PaperMultiExponentDot n => F (paperMultiJoinExpDot a b))
        (paperMultiMonomialDot a x*paperMultiVectorEvalDot (paperMultiTimeSliceArrayDot a f) y j) := by
    have he : Function.Injective (paperMultiJoinExpDot (n:=n) a) := by
      intro b c h
      have h' := congrArg (paperMultiParameterExpDot (s:=s) (n:=n)) h
      simpa only [paperMultiParameterExp_join_dot] using h'
    have h := (hF.comp_injective he).hasSum
    have hEq : (∑' b : PaperMultiExponentDot n,F (paperMultiJoinExpDot a b))=
        paperMultiMonomialDot a x*paperMultiVectorEvalDot (paperMultiTimeSliceArrayDot a f) y j := by
      calc
        _ = ∑' b : PaperMultiExponentDot n,paperMultiMonomialDot a x*
            (f (paperMultiJoinExpDot a b,j)*paperMultiMonomialDot b y) := by
          apply tsum_congr
          intro b
          change f (paperMultiJoinExpDot a b,j)*
            paperMultiMonomialDot (paperMultiJoinExpDot a b) (Fin.append x y)=_
          rw [paperMultiJoin_monomial_append_dot]
          ring
        _ = _ := tsum_mul_left
    exact hEq ▸ h
  exact hAll.sigma hFiber

/-- Uniformly at each parameter point in the fixed ball, the time
coefficient series has positive-radius absolute summability with the
SAME radius. No separate coefficient-dependent positive radii. -/
theorem paperMultiTimeSlices_weighted_summable_dot {s n m : ℕ}
    (f : PaperMultiTermDot (s+n) m→ℝ)
    (r : ℝ) (hr : 0<r)
    (hS : Summable (fun k => |f k| *r^paperMultiTotalDegreeDot k.1))
    (y : Fin n→ℝ) (hy : ‖y‖≤r) (j : Fin m) :
    Summable (fun a : PaperMultiExponentDot s =>
      |paperMultiVectorEvalDot (paperMultiTimeSliceArrayDot a f) y j| *r^paperMultiTotalDegreeDot a) := by
  let H (u : PaperMultiExponentDot (s+n)) := |f (u,j)| *r^paperMultiTotalDegreeDot u
  have hH : Summable H := hS.comp_injective
    (i:=fun u : PaperMultiExponentDot (s+n) => (u,j)) (fun _ _ h => congrArg Prod.fst h)
  have hSig : Summable (fun p : Σ a : PaperMultiExponentDot s,PaperMultiExponentDot n =>
      H (paperMultiJoinExpDot p.1 p.2)) := (paperMultiTimeParameterEquivDot s n).summable_iff.mpr hH
  have hOut : Summable (fun a : PaperMultiExponentDot s =>
    ∑' b : PaperMultiExponentDot n,H (paperMultiJoinExpDot a b)) := hSig.sigma
  apply hOut.of_nonneg_of_le (fun _ => by positivity)
  intro a
  have he : Function.Injective (paperMultiJoinExpDot (n:=n) a) := by
    intro b c h
    have h' := congrArg (paperMultiParameterExpDot (s:=s) (n:=n)) h
    simpa only [paperMultiParameterExp_join_dot] using h'
  have hRest := hH.comp_injective he
  let c (b : PaperMultiExponentDot n) := f (paperMultiJoinExpDot a b,j)
  have hPar : Summable (fun b : PaperMultiExponentDot n => |c b| *r^paperMultiTotalDegreeDot b) := by
    have hs := hRest.mul_right (r^paperMultiTotalDegreeDot a)⁻¹
    apply hs.congr
    intro b
    change (|c b| *r^paperMultiTotalDegreeDot (paperMultiJoinExpDot a b))*
        (r^paperMultiTotalDegreeDot a)⁻¹=_
    rw [paperMultiJoin_degree_dot,pow_add]
    calc
      _ = (r^paperMultiTotalDegreeDot a*(r^paperMultiTotalDegreeDot a)⁻¹)*
          (|c b| *r^paperMultiTotalDegreeDot b) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (ne_of_gt (pow_pos hr _)),one_mul]
  have hAbs := paperMultiScalarEval_summable_dot c hPar y hy
  have hNorm : |paperMultiScalarEvalDot c y|≤∑' b,|c b*paperMultiMonomialDot b y| := by
    unfold paperMultiScalarEvalDot
    simpa only [Real.norm_eq_abs] using (norm_tsum_le_tsum_norm
      (show Summable (fun b => ‖c b*paperMultiMonomialDot b y‖) from
        by simpa only [Real.norm_eq_abs] using hAbs))
  calc
    _ = |paperMultiScalarEvalDot c y| *r^paperMultiTotalDegreeDot a := rfl
    _ ≤ (∑' b,|c b*paperMultiMonomialDot b y|)*r^paperMultiTotalDegreeDot a :=
      mul_le_mul_of_nonneg_right hNorm (pow_nonneg hr.le _)
    _ = ∑' b,|c b*paperMultiMonomialDot b y| *r^paperMultiTotalDegreeDot a := by rw [tsum_mul_right]
    _ ≤ _ := (hAbs.mul_right (r^paperMultiTotalDegreeDot a)).tsum_le_tsum (fun b => by
      change |c b*paperMultiMonomialDot b y| *r^paperMultiTotalDegreeDot a ≤
        |c b| *r^paperMultiTotalDegreeDot (paperMultiJoinExpDot a b)
      rw [abs_mul,paperMultiJoin_degree_dot,pow_add]
      calc
        _ ≤ (|c b| *r^paperMultiTotalDegreeDot b)*r^paperMultiTotalDegreeDot a :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (paperMultiMonomial_abs_le_radius_dot b y hy) (abs_nonneg _))
            (pow_nonneg hr.le _)
        _ = _ := by ring) hRest

def paperMultiOneTimeDegreeDot (d : ℕ) : PaperMultiExponentDot 1 := fun _ => d

def paperMultiOneTimeDegreeEquivDot : ℕ ≃ PaperMultiExponentDot 1 where
  toFun := paperMultiOneTimeDegreeDot
  invFun a := a 0
  left_inv _ := rfl
  right_inv a := funext (fun i => congrArg a (Subsingleton.elim (0:Fin 1) i))

theorem paperMultiOneTimeDegree_total_dot (d : ℕ) :
    paperMultiTotalDegreeDot (paperMultiOneTimeDegreeDot d)=d := by
  simp [paperMultiTotalDegreeDot,paperMultiOneTimeDegreeDot]

theorem paperMultiOneTimeDegree_monomial_dot (d : ℕ) (t : ℝ) :
    paperMultiMonomialDot (paperMultiOneTimeDegreeDot d) (fun _ => t)=t^d := by
  simp [paperMultiMonomialDot,paperMultiOneTimeDegreeDot]

noncomputable def paperMultiActualScalarTimeSliceCoeffDot {n m : ℕ}
    (f : PaperMultiTermDot (1+n) m→ℝ) (y : Fin n→ℝ) (j : Fin m) (d : ℕ) : ℝ :=
  paperMultiVectorEvalDot (paperMultiTimeSliceArrayDot (paperMultiOneTimeDegreeDot d) f) y j

/-- The true scalar time slice has a formal multilinear power series on
a common actual ball. Its coefficients, as Mathlib's analytic power
series, are the ordinary Taylor slices of the original joint array. -/
theorem paperMultiActualScalarTimeSlice_powerSeries_dot {n m : ℕ}
    (f : PaperMultiTermDot (1+n) m→ℝ) (r : ℝ≥0) (hr : 0<r)
    (hS : Summable (fun k => |f k| *(r:ℝ)^paperMultiTotalDegreeDot k.1))
    (y : Fin n→ℝ) (hy : ‖y‖≤(r:ℝ)) (j : Fin m) :
    HasFPowerSeriesOnBall (fun t : ℝ => paperMultiVectorEvalDot f (Fin.append (fun _ : Fin 1 => t) y) j)
      (FormalMultilinearSeries.ofScalars ℝ (paperMultiActualScalarTimeSliceCoeffDot f y j))
      0 (r:ℝ≥0∞) := by
  let c := paperMultiActualScalarTimeSliceCoeffDot f y j
  have hr' : 0<(r:ℝ) := by exact_mod_cast hr
  have hS' := paperMultiTimeSlices_weighted_summable_dot (s:=1) (n:=n) f (r:ℝ) hr' hS y hy j
  have hc : Summable (fun d : ℕ => |c d| *(r:ℝ)^d) := by
    have h := paperMultiOneTimeDegreeEquivDot.summable_iff.mpr hS'
    change Summable (fun d : ℕ =>
      |c d| *(r:ℝ)^paperMultiTotalDegreeDot (paperMultiOneTimeDegreeDot d)) at h
    simpa only [paperMultiOneTimeDegree_total_dot] using h
  refine ⟨(FormalMultilinearSeries.ofScalars ℝ c).le_radius_of_summable ?_,
    by exact_mod_cast hr,?_⟩
  · simpa only [FormalMultilinearSeries.ofScalars_norm,Real.norm_eq_abs] using hc
  · intro t ht
    have hte : (↑‖t‖₊ : ℝ≥0∞)<↑r := by
      simpa only [eNorm_eq_nnNorm] using mem_eball_zero_iff.mp ht
    have ht' : ‖t‖ < (r:ℝ) := NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hte)
    have hTime : ‖(fun _ : Fin 1 => t)‖≤(r:ℝ) :=
      (pi_norm_le_iff_of_nonneg r.coe_nonneg).2 (fun _ => ht'.le)
    have h := paperMultiTimeSlices_hasSum_dot (s:=1) (n:=n) f (r:ℝ) hr' hS
      (fun _ => t) y hTime hy j
    have h' := paperMultiOneTimeDegreeEquivDot.hasSum_iff.mpr h
    change HasSum (fun d : ℕ => paperMultiMonomialDot (paperMultiOneTimeDegreeDot d)
      (fun _ : Fin 1 => t)*c d) _ at h'
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq,paperMultiOneTimeDegree_monomial_dot,
      smul_eq_mul,mul_comm,zero_add] using h'

/-- The actual ordinary real time derivative is exactly the corresponding
slice, including its literal 1/d! normalization. One radius before all
orders and parameter points, no coefficientwise neighborhood choice. -/
theorem paperMultiActualScalarTimeSlice_iteratedDeriv_dot {n m : ℕ}
    (f : PaperMultiTermDot (1+n) m→ℝ) (r : ℝ≥0) (hr : 0<r)
    (hS : Summable (fun k => |f k| *(r:ℝ)^paperMultiTotalDegreeDot k.1))
    (y : Fin n→ℝ) (hy : ‖y‖≤(r:ℝ)) (j : Fin m) (d : ℕ) :
    ((d.factorial:ℝ)⁻¹) • iteratedDeriv d
      (fun t : ℝ => paperMultiVectorEvalDot f (Fin.append (fun _ : Fin 1 => t) y) j) 0 =
      paperMultiActualScalarTimeSliceCoeffDot f y j d := by
  have hP := paperMultiActualScalarTimeSlice_powerSeries_dot f r hr hS y hy j
  have h := hP.factorial_smul (1:ℝ) d
  change d.factorial • (FormalMultilinearSeries.ofScalars ℝ
    (paperMultiActualScalarTimeSliceCoeffDot f y j)) d (fun _ => (1:ℝ)) =
      iteratedDeriv d (fun t : ℝ => paperMultiVectorEvalDot f (Fin.append (fun _ : Fin 1 => t) y) j) 0 at h
  rw [← h,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)),one_smul,
    FormalMultilinearSeries.ofScalars_apply_eq,one_pow,smul_eq_mul,mul_one]

#print axioms paperMultiAppendPoint_norm_le_dot
#print axioms paperMultiAppendPoint_norm_lt_dot
#print axioms paperMultiJoin_monomial_append_dot
#print axioms paperMultiTimeSlices_hasSum_dot
#print axioms paperMultiTimeSlices_weighted_summable_dot
#print axioms paperMultiOneTimeDegree_total_dot
#print axioms paperMultiOneTimeDegree_monomial_dot
#print axioms paperMultiActualScalarTimeSlice_powerSeries_dot
#print axioms paperMultiActualScalarTimeSlice_iteratedDeriv_dot

end Wigner.SupplementPV.AnalyticGerms
