module
public import WignerSupplementBivariateTaylorConvergenceDot
public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Wigner.SupplementPV.AnalyticWordControlDot
open scoped Topology NNReal ENNReal BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Strengthen the existing common-radius change-origin coefficient receiver
to expose the actual multilinear coefficient, rather than an existential
series. This is useful for a uniform geometric bound in both indices. -/
theorem oneParamBivCoeff_changeOrigin_exact_dot (f : ℝ → ℝ → E)
    (p : FormalMultilinearSeries ℝ (ℝ × ℝ) E) (r : ℝ≥0∞)
    (hf : HasFPowerSeriesOnBall (fun z : ℝ × ℝ => f z.1 z.2) p 0 r) (i j : ℕ) :
    ordinaryBivariateTaylorCoeffDot f i j =
      (p.changeOriginSeries i j (fun _ => ((0,1):ℝ × ℝ))) (fun _ => (1,0)) := by
  let L : ContinuousMultilinearMap ℝ (fun _ : Fin i => ℝ × ℝ) E →L[ℝ] E :=
    paperBivPureXEvalDot i
  have h := (p.hasFPowerSeriesOnBall_changeOrigin i hf.radius_pos).mono hf.r_pos hf.r_le
  have h' : HasFPowerSeriesOnBall (fun z : ℝ × ℝ => p.changeOrigin z i)
      (p.changeOriginSeries i) (paperBivAxisYDot 0) r := by
    simpa only [map_zero] using h
  have h'' := h'.compContinuousLinearMap (u:=paperBivAxisYDot)
  have hY : HasFPowerSeriesOnBall (fun y : ℝ => p.changeOrigin (0,y) i)
      ((p.changeOriginSeries i).compContinuousLinearMap paperBivAxisYDot) 0 r := by
    simpa only [Function.comp_def,paperBivAxisY_apply_dot,paperBivAxisY_enorm_dot,div_one] using h''
  have hq : HasFPowerSeriesOnBall (fun y => ordinaryTaylorCoeffDot (fun x => f x y) i)
      (L.compFormalMultilinearSeries ((p.changeOriginSeries i).compContinuousLinearMap paperBivAxisYDot))
      0 r := by
    apply (L.comp_hasFPowerSeriesOnBall hY).congr
    intro y hy
    exact (paperBiv_xCoeff_changeOrigin_dot f p r hf y (mem_eball_zero_iff.mp hy) i).symm
  unfold ordinaryBivariateTaylorCoeffDot
  rw [ordinaryTaylorCoeff_eq_powerSeries_diag_dot _ _ _ hq j]
  change paperBivPureXEvalDot i
    (p.changeOriginSeries i j (fun _ => paperBivAxisYDot 1)) = _
  simp only [paperBivAxisY_apply_dot,paperBivPureXEval_apply_dot]

/-- Uniform geometric bound on the actual two-variable Taylor coefficients
of any jointly analytic function at the origin. The change-origin series
uses at most 2^(i+j) choices of slots. -/
theorem oneParamBivCoeff_analytic_geometric_dot (f : ℝ → ℝ → E)
    (hf : AnalyticAt ℝ (fun z : ℝ × ℝ => f z.1 z.2) 0) :
    ∃ C K : ℝ, 1 ≤ C ∧ 1 ≤ K ∧
      ∀ i j : ℕ, ‖ordinaryBivariateTaylorCoeffDot f i j‖ ≤ C*K^(i+j) := by
  obtain ⟨p,r,hp⟩ := hf
  obtain ⟨s,hs,hsr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp.radius_pos
  have hs' : 0 < s := by exact_mod_cast hs
  obtain ⟨B,_hB,hbound⟩ := p.norm_le_div_pow_of_pos_of_lt_radius hs' hsr
  let C := max 1 B
  let K := max 1 ((s:ℝ)⁻¹)
  have hC : 1 ≤ C := le_max_left _ _
  have hK : 1 ≤ K := le_max_left _ _
  have hK' : 1 ≤ 2*K := by linarith
  have hpBound (n : ℕ) : ‖p n‖ ≤ C*K^n := by
    calc
      _ ≤ B/(s:ℝ)^n := hbound n
      _ = B*((s:ℝ)⁻¹)^n := by rw [div_eq_mul_inv,inv_pow]
      _ ≤ C*K^n := mul_le_mul (le_max_right _ _)
        (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _) (by positivity) (zero_le_one.trans hC)
  refine ⟨C,2*K,hC,hK',?_⟩
  intro i j
  rw [oneParamBivCoeff_changeOrigin_exact_dot f p r hp i j]
  let Q := p.changeOriginSeries i j
  have hX :
      ‖Q (fun _ => ((0,1):ℝ × ℝ)) (fun _ => (1,0))‖ ≤
        ‖Q (fun _ => ((0,1):ℝ × ℝ))‖ := by
    simpa [Prod.norm_def] using
      (Q (fun _ => ((0,1):ℝ × ℝ))).le_opNorm (fun _ => ((1,0):ℝ × ℝ))
  have hY : ‖Q (fun _ => ((0,1):ℝ × ℝ))‖ ≤ ‖Q‖ := by
    simpa [Prod.norm_def] using Q.le_opNorm (fun _ => ((0,1):ℝ × ℝ))
  have hCard : Fintype.card {t : Finset (Fin (i+j)) // t.card = j} ≤ 2^(i+j) := by
    calc
      _ ≤ Fintype.card (Finset (Fin (i+j))) :=
        Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      _ = _ := by simp
  have hQ : ‖Q‖ ≤ (2:ℝ)^(i+j)*‖p (i+j)‖ := by
    unfold Q FormalMultilinearSeries.changeOriginSeries
    calc
      _ ≤ ∑ t : {t : Finset (Fin (i+j)) // t.card = j},
          ‖p.changeOriginSeriesTerm i j t.1 t.2‖ := norm_sum_le Finset.univ (fun t : {t : Finset (Fin (i+j)) // t.card = j} => p.changeOriginSeriesTerm i j t.1 t.2)
      _ = (Fintype.card {t : Finset (Fin (i+j)) // t.card = j}:ℝ)*‖p (i+j)‖ := by
        simp [FormalMultilinearSeries.norm_changeOriginSeriesTerm,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) (norm_nonneg _)
  calc
    _ ≤ ‖Q‖ := hX.trans hY
    _ ≤ (2:ℝ)^(i+j)*‖p (i+j)‖ := hQ
    _ ≤ (2:ℝ)^(i+j)*(C*K^(i+j)) := mul_le_mul_of_nonneg_left (hpBound _) (by positivity)
    _ = C*(2*K)^(i+j) := by rw [mul_pow]; ring

#check oneParamBivCoeff_changeOrigin_exact_dot
#print axioms oneParamBivCoeff_changeOrigin_exact_dot
#check oneParamBivCoeff_analytic_geometric_dot
#print axioms oneParamBivCoeff_analytic_geometric_dot

end Wigner.Supplement51.Parametric
