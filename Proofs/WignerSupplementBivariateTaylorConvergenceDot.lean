module
public import WignerSupplementOrdinaryTaylorConvergenceDot
public import WignerSupplementActualRadialAdjointCoefficientDot
public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Normed.Operator.Prod

@[expose] public section

/-! Actual iterated ordinary two-variable Taylor convergence on a
common small square. No radius is selected separately for each
outer coefficient. The change-origin series of a single
two-variable analytic expansion gives a common analytic radius
for every slice coefficient. -/
noncomputable section
namespace Wigner.SupplementPV.AnalyticWordControlDot
open Filter
open scoped Topology ENNReal NNReal BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [hComplete : CompleteSpace E]

def paperBivAxisXDot : ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.id ℝ ℝ).prod 0

def paperBivAxisYDot : ℝ →L[ℝ] ℝ × ℝ :=
  (0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)

@[simp] theorem paperBivAxisX_apply_dot (x : ℝ) : paperBivAxisXDot x = (x,0) := rfl
@[simp] theorem paperBivAxisY_apply_dot (y : ℝ) : paperBivAxisYDot y = (0,y) := rfl

theorem paperBivAxisX_enorm_dot : ‖paperBivAxisXDot‖ₑ = 1 := by
  have h : ‖paperBivAxisXDot‖ = 1 := by
    rw [paperBivAxisXDot,ContinuousLinearMap.opNorm_prod]
    simp [Prod.norm_def]
  change (↑‖paperBivAxisXDot‖₊ : ℝ≥0∞) = 1
  have hn : ‖paperBivAxisXDot‖₊ = 1 := NNReal.eq h
  exact_mod_cast hn

theorem paperBivAxisY_enorm_dot : ‖paperBivAxisYDot‖ₑ = 1 := by
  have h : ‖paperBivAxisYDot‖ = 1 := by
    rw [paperBivAxisYDot,ContinuousLinearMap.opNorm_prod]
    simp [Prod.norm_def]
  change (↑‖paperBivAxisYDot‖₊ : ℝ≥0∞) = 1
  have hn : ‖paperBivAxisYDot‖₊ = 1 := NNReal.eq h
  exact_mod_cast hn

theorem paperBiv_axisY_nnnorm_dot (y : ℝ) : ‖((0,y) : ℝ × ℝ)‖₊ = ‖y‖₊ :=
  NNReal.eq (by simp)

/-- Continuous-linear evaluation of a multilinear coefficient on
the pure first axis, with operator bound one. -/
def paperBivPureXEvalDot (i : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin i => ℝ × ℝ) E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun A => A (fun _ => (1,0))
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
    1 (fun A => by
      simpa [Prod.norm_def] using A.le_opNorm (fun _ => ((1,0):ℝ×ℝ)))

omit hComplete in
@[simp] theorem paperBivPureXEval_apply_dot (i : ℕ)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin i => ℝ × ℝ) E) :
    paperBivPureXEvalDot i A = A (fun _ => (1,0)) := rfl

theorem ordinaryTaylorCoeff_eq_powerSeries_diag_dot (f : ℝ → E)
    (p : FormalMultilinearSeries ℝ ℝ E) (r : ℝ≥0∞)
    (hf : HasFPowerSeriesOnBall f p 0 r) (i : ℕ) :
    ordinaryTaylorCoeffDot f i = p i (fun _ => 1) := by
  have h := hf.factorial_smul (1:ℝ) i
  change i.factorial • p i (fun _ => (1:ℝ)) = iteratedDeriv i f 0 at h
  unfold ordinaryTaylorCoeffDot
  rw [←h,←Nat.cast_smul_eq_nsmul ℝ,smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)),one_smul]

/-- Actual x-slice expansion around (0,y), transported by the
isometric first-axis map. -/
theorem paperBiv_xSlice_powerSeries_dot (f : ℝ → ℝ → E)
    (p : FormalMultilinearSeries ℝ (ℝ×ℝ) E) (r : ℝ≥0∞)
    (hf : HasFPowerSeriesOnBall (fun z : ℝ×ℝ => f z.1 z.2) p 0 r)
    (y : ℝ) (hy : (↑‖y‖₊ : ℝ≥0∞) < r) :
    HasFPowerSeriesOnBall (fun x : ℝ => f x y)
      ((p.changeOrigin (0,y)).compContinuousLinearMap paperBivAxisXDot)
      0 (r - ‖y‖₊) := by
  have hy' : (↑‖((0,y):ℝ×ℝ)‖₊ : ℝ≥0∞) < r := by
    simpa only [paperBiv_axisY_nnnorm_dot] using hy
  have h := (hf.changeOrigin hy').comp_sub (-(0,y))
  have h' : HasFPowerSeriesOnBall
      (fun z : ℝ×ℝ => f (z+(0,y)).1 (z+(0,y)).2)
      (p.changeOrigin (0,y)) (paperBivAxisXDot 0) (r-‖y‖₊) := by
    simpa only [zero_add,add_neg_cancel,sub_neg_eq_add,map_zero,
      paperBiv_axisY_nnnorm_dot] using h
  have h'' := h'.compContinuousLinearMap (u:=paperBivAxisXDot)
  simpa only [Function.comp_def,paperBivAxisX_apply_dot,Prod.mk_add_mk,
    add_zero,zero_add,paperBivAxisX_enorm_dot,div_one] using h''

/-- The actual x-Taylor coefficient at height y is the
change-origin multilinear coefficient evaluated on the x-axis. -/
theorem paperBiv_xCoeff_changeOrigin_dot (f : ℝ → ℝ → E)
    (p : FormalMultilinearSeries ℝ (ℝ×ℝ) E) (r : ℝ≥0∞)
    (hf : HasFPowerSeriesOnBall (fun z : ℝ×ℝ => f z.1 z.2) p 0 r)
    (y : ℝ) (hy : (↑‖y‖₊ : ℝ≥0∞) < r) (i : ℕ) :
    ordinaryTaylorCoeffDot (fun x => f x y) i =
      paperBivPureXEvalDot i (p.changeOrigin (0,y) i) := by
  rw [ordinaryTaylorCoeff_eq_powerSeries_diag_dot _ _ _
    (paperBiv_xSlice_powerSeries_dot f p r hf y hy)]
  rfl

/-- Every x-coefficient is an actual analytic function of y on
the entire original ball radius, uniformly in its order i. -/
theorem paperBiv_xCoeff_powerSeries_y_sameRadius_dot (f : ℝ → ℝ → E)
    (p : FormalMultilinearSeries ℝ (ℝ×ℝ) E) (r : ℝ≥0∞)
    (hf : HasFPowerSeriesOnBall (fun z : ℝ×ℝ => f z.1 z.2) p 0 r) (i : ℕ) :
    ∃ q : FormalMultilinearSeries ℝ ℝ E,
      HasFPowerSeriesOnBall (fun y => ordinaryTaylorCoeffDot (fun x => f x y) i) q 0 r := by
  let L : ContinuousMultilinearMap ℝ (fun _ : Fin i => ℝ×ℝ) E →L[ℝ] E :=
    paperBivPureXEvalDot i
  have h := (p.hasFPowerSeriesOnBall_changeOrigin i hf.radius_pos).mono hf.r_pos hf.r_le
  have h' : HasFPowerSeriesOnBall (fun z : ℝ×ℝ => p.changeOrigin z i)
      (p.changeOriginSeries i) (paperBivAxisYDot 0) r := by
    simpa only [map_zero] using h
  have h'' := h'.compContinuousLinearMap (u:=paperBivAxisYDot)
  have hY : HasFPowerSeriesOnBall (fun y : ℝ => p.changeOrigin (0,y) i)
      ((p.changeOriginSeries i).compContinuousLinearMap paperBivAxisYDot) 0 r := by
    simpa only [Function.comp_def,paperBivAxisY_apply_dot,paperBivAxisY_enorm_dot,div_one] using h''
  refine ⟨L.compFormalMultilinearSeries
    ((p.changeOriginSeries i).compContinuousLinearMap paperBivAxisYDot),?_⟩
  apply (L.comp_hasFPowerSeriesOnBall hY).congr
  intro y hy
  exact (paperBiv_xCoeff_changeOrigin_dot f p r hf y (mem_eball_zero_iff.mp hy) i).symm

/-- One genuine common square of convergence for the outer slice
series and *every* inner bivariate coefficient series. -/
theorem ordinaryBivariateTaylor_iterated_hasSum_dot (f : ℝ → ℝ → E)
    (hf : AnalyticAt ℝ (fun z : ℝ×ℝ => f z.1 z.2) 0) :
    ∃ s : ℝ≥0, 0 < s ∧ ∀ x y : ℝ, ‖x‖₊ < s → ‖y‖₊ < s →
      HasSum (fun i : ℕ => x^i • ordinaryTaylorCoeffDot (fun t => f t y) i) (f x y) ∧
      ∀ i : ℕ, HasSum (fun j : ℕ => y^j • ordinaryBivariateTaylorCoeffDot f i j)
        (ordinaryTaylorCoeffDot (fun t => f t y) i) := by
  obtain ⟨p,r,hp⟩ := hf
  obtain ⟨R,hR,hRr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp.r_pos
  have hR' : 0 < R := by exact_mod_cast hR
  have h : HasFPowerSeriesOnBall (fun z : ℝ×ℝ => f z.1 z.2) p 0 (R:ℝ≥0∞) :=
    hp.mono hR hRr.le
  let s : ℝ≥0 := R/2
  have hs : 0 < s := by dsimp [s]; positivity
  refine ⟨s,hs,?_⟩
  intro x y hx hy
  have hss : s+s = R := by apply NNReal.eq; simp [s]
  have hxy : ‖x‖₊+‖y‖₊ < R := (add_lt_add hx hy).trans_eq hss
  have hyR : ‖y‖₊ < R := by
    exact (le_add_left le_rfl).trans_lt hxy
  have hyR' : (↑‖y‖₊:ℝ≥0∞) < ↑R := by exact_mod_cast hyR
  have hxR : (↑‖x‖₊+↑‖y‖₊:ℝ≥0∞) < ↑R := by exact_mod_cast hxy
  have hxR' : x ∈ Metric.eball 0 ((R:ℝ≥0∞)-‖y‖₊) :=
    mem_eball_zero_iff.mpr (lt_tsub_iff_right.mpr (by simpa only [eNorm_eq_nnNorm] using hxR))
  refine ⟨ordinaryTaylorCoeff_hasSum_onBall_dot _ _ _
    (paperBiv_xSlice_powerSeries_dot f p (R:ℝ≥0∞) h y hyR') x hxR',?_⟩
  intro i
  obtain ⟨q,hq⟩ := paperBiv_xCoeff_powerSeries_y_sameRadius_dot f p (R:ℝ≥0∞) h i
  exact ordinaryTaylorCoeff_hasSum_onBall_dot _ q (R:ℝ≥0∞) hq y
    (mem_eball_zero_iff.mpr hyR')

#print axioms paperBivAxisX_enorm_dot
#print axioms paperBivAxisY_enorm_dot
#print axioms paperBivPureXEval_apply_dot
#print axioms ordinaryTaylorCoeff_eq_powerSeries_diag_dot
#print axioms paperBiv_xSlice_powerSeries_dot
#print axioms paperBiv_xCoeff_changeOrigin_dot
#print axioms paperBiv_xCoeff_powerSeries_y_sameRadius_dot
#print axioms ordinaryBivariateTaylor_iterated_hasSum_dot
end Wigner.SupplementPV.AnalyticWordControlDot
