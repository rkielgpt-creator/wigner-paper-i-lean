module
public import WignerSupplementBivariateTaylorConvergenceDot
public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Topology.Compactness.Compact

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set Metric Wigner.SupplementPV.AnalyticWordControlDot
open scoped Topology NNReal ENNReal BigOperators

section ChangeOrigin
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- The actual translated Taylor series has a *common* weighted
coefficient majorant for every translation in a fixed smaller ball.
Use the full absolutely summable native change-origin double
series, not separate radius bounds depending on the translated
origin. In particular the majorant is uniform in the Taylor order. -/
theorem oneParamFormalChangeOrigin_uniform_weighted_dot
    (p : FormalMultilinearSeries ℝ X E) (r s : ℝ≥0)
    (hrs : (r+s:ℝ≥0∞)<p.radius) :
    ∃ C : ℝ≥0,∀ x : X,‖x‖₊≤r→∀ k : ℕ,‖p.changeOrigin x k‖₊*s^k≤C := by
  let I (k : ℕ) := Σ l : ℕ, { a : Finset (Fin (k+l)) // a.card=l }
  let F (k : ℕ) (a : I k) : ℝ≥0 := ‖p (k+a.1)‖₊*r^a.1*s^k
  have hS : Summable (fun a : Σ k,I k=>F a.1 a.2) :=
    p.changeOriginSeries_summable_aux₁ hrs
  have hInner := (NNReal.summable_sigma.1 hS).1
  have hOuter := (NNReal.summable_sigma.1 hS).2
  refine ⟨∑' k,∑' a : I k,F k a,?_⟩
  intro x hx k
  have hxR : (‖x‖₊:ℝ≥0∞)<p.radius :=
    (ENNReal.coe_le_coe.mpr hx).trans_lt ((le_add_right le_rfl).trans_lt hrs)
  have hX := (p.changeOriginSeries_summable_aux₂ hxR k).mul_right (s^k)
  calc
    _ ≤ (∑' a : I k,‖p (k+a.1)‖₊*‖x‖₊^a.1)*s^k :=
      mul_le_mul_of_nonneg_right (p.nnNorm_changeOrigin_le k hxR) zero_le
    _ = ∑' a : I k,‖p (k+a.1)‖₊*‖x‖₊^a.1*s^k :=
      (NNReal.tsum_mul_right _ _).symm
    _ ≤ ∑' a : I k,F k a := by
      apply hX.tsum_le_tsum _ (hInner k)
      intro a
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le hx _) zero_le) zero_le
    _ ≤ _ := hOuter.le_tsum' k

/-- Actual ordinary coefficients of all norm-one directional
restrictions centered in a smaller neighborhood of one analytic
point. A true re-centering and an actual continuous linear
restriction supply their literal Taylor coefficient series. -/
theorem oneParamAnalyticDirectionalCoeff_local_geometric_dot
    (f : X→E) (x : X) (hf : AnalyticAt ℝ f x)
    (L : ℝ→L[ℝ] X) (hL : ‖L‖≤1) :
    ∃ (r C K : ℝ),0<r ∧ 0≤C ∧ 1≤K ∧
      ∀ y∈ball x r,∀ n : ℕ,
        ‖ordinaryTaylorCoeffDot (fun t : ℝ=>f (y+L t)) n‖≤C*K^n := by
  obtain ⟨p,R,hp⟩ := hf
  obtain ⟨a,ha,haR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp.r_pos
  have ha' : 0<a := by exact_mod_cast ha
  let r : ℝ≥0 := a/2
  have hr : 0<r := div_pos ha' zero_lt_two
  have hrR : (r+r:ℝ≥0∞)<R := by
    rw [←ENNReal.coe_add,show r+r=a from add_halves a]
    exact haR
  obtain ⟨C,hC⟩ := oneParamFormalChangeOrigin_uniform_weighted_dot p r r (hrR.trans_le hp.r_le)
  let K := max 1 ((r:ℝ)⁻¹)
  have hr' : 0<(r:ℝ) := by exact_mod_cast hr
  refine ⟨(r:ℝ),(C:ℝ),K,hr',NNReal.coe_nonneg C,le_max_left _ _,?_⟩
  intro y hy n
  have hy' : ‖y-x‖<(r:ℝ) := by
    simpa only [Metric.mem_ball,dist_eq_norm] using hy
  have hyR : ‖y-x‖₊≤r := by exact_mod_cast hy'.le
  have hyRad : (‖y-x‖₊:ℝ≥0∞)<R :=
    (ENNReal.coe_le_coe.mpr hyR).trans_lt ((le_add_right le_rfl).trans_lt hrR)
  let q := p.changeOrigin (y-x)
  have hq : HasFPowerSeriesOnBall f q y (R-‖y-x‖₊) := by
    have h := hp.changeOrigin hyRad
    rw [show x+(y-x)=y by abel] at h
    exact h
  have hshift : HasFPowerSeriesOnBall (fun z : X=>f (z+y)) q (L 0) (R-‖y-x‖₊) := by
    rw [map_zero]
    simpa only [sub_neg_eq_add,add_neg_cancel] using hq.comp_sub (-y)
  have hline := hshift.compContinuousLinearMap (u:=L)
  have he : ((fun z : X=>f (z+y))∘ L)=(fun t : ℝ=>f (y+L t)) := by
    funext t
    change f (L t+y)=f (y+L t)
    rw [add_comm]
  rw [he] at hline
  have hNorm : ‖q n‖*(r:ℝ)^n≤(C:ℝ) := by
    change ‖p.changeOrigin (y-x) n‖*(r:ℝ)^n≤(C:ℝ)
    exact_mod_cast hC (y-x) hyR n
  have hBound : ‖q n‖≤(C:ℝ)/(r:ℝ)^n :=
    (le_div_iff₀ (pow_pos hr' n)).mpr hNorm
  rw [ordinaryTaylorCoeff_eq_powerSeries_diag_dot _ _ _ hline n]
  calc
    _ ≤ ‖q.compContinuousLinearMap L n‖*∏ j : Fin n,‖(1:ℝ)‖ :=
      ContinuousMultilinearMap.le_opNorm _ _
    _ = ‖q.compContinuousLinearMap L n‖ := by simp
    _ ≤ ‖q n‖*‖L‖^n := q.norm_compContinuousLinearMap_le L n
    _ ≤ ‖q n‖ := mul_le_of_le_one_right (norm_nonneg _) (by
      simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg L) hL n)
    _ ≤ (C:ℝ)/(r:ℝ)^n := hBound
    _ = (C:ℝ)*((r:ℝ)⁻¹)^n := by rw [div_eq_mul_inv,inv_pow]
    _ ≤ (C:ℝ)*K^n := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _) (NNReal.coe_nonneg C)

/-- Compact-uniform *geometric* ordinary directional coefficient
bounds from actual real analyticity on the compact set. This is
stronger than possessing one unrelated bound for each derivative
order. The finite cover and its analytic change-origin majorants
are selected before any Taylor order and center. -/
theorem oneParamAnalyticDirectionalCoeff_compact_geometric_dot
    (f : X→E) (S : Set X) (hS : IsCompact S)
    (hf : ∀ x∈S,AnalyticAt ℝ f x) (L : ℝ→L[ℝ] X) (hL : ‖L‖≤1) :
    ∃ C K : ℝ,0≤C ∧ 1≤K ∧ ∀ y∈S,∀ n : ℕ,
      ‖ordinaryTaylorCoeffDot (fun t : ℝ=>f (y+L t)) n‖≤C*K^n := by
  classical
  have hLocal (p : S) := oneParamAnalyticDirectionalCoeff_local_geometric_dot f p.1
    (hf p.1 p.2) L hL
  choose r C K hr hC hK hBd using hLocal
  let U (p : S) := ball p.1 (r p)
  have hU : ∀ p : S,IsOpen (U p) := fun _=>isOpen_ball
  have hCover : S⊆⋃ p : S,U p := by
    intro y hy
    let p : S := ⟨y,hy⟩
    exact Set.mem_iUnion.mpr ⟨p,Metric.mem_ball_self (hr p)⟩
  obtain ⟨F,hF⟩ := hS.elim_finite_subcover U hU hCover
  let C₀ := ∑ p∈F,C p
  let K₀ := 1+∑ p∈F,K p
  have hC₀ : 0≤C₀ := Finset.sum_nonneg (fun p _=>hC p)
  have hKsum : 0≤∑ p∈F,K p := Finset.sum_nonneg (fun p _=>zero_le_one.trans (hK p))
  have hK₀ : 1≤K₀ := by dsimp only [K₀]; linarith
  refine ⟨C₀,K₀,hC₀,hK₀,?_⟩
  intro y hy n
  have hPick : ∃ p∈F,y∈U p := by simpa only [Set.mem_iUnion, exists_prop] using hF hy
  obtain ⟨p,hp,hyp⟩ := hPick
  have hc : C p≤C₀ := Finset.single_le_sum (fun q _=>hC q) hp
  have hk : K p≤K₀ := by
    have h := Finset.single_le_sum (fun q _=>zero_le_one.trans (hK q)) hp
    dsimp only [K₀]
    linarith
  exact (hBd p y hyp n).trans (mul_le_mul hc
    (pow_le_pow_left₀ (zero_le_one.trans (hK p)) hk _) (pow_nonneg (zero_le_one.trans (hK p)) _) hC₀)

end ChangeOrigin

#check oneParamFormalChangeOrigin_uniform_weighted_dot
#print axioms oneParamFormalChangeOrigin_uniform_weighted_dot
#check oneParamAnalyticDirectionalCoeff_local_geometric_dot
#print axioms oneParamAnalyticDirectionalCoeff_local_geometric_dot
#check oneParamAnalyticDirectionalCoeff_compact_geometric_dot
#print axioms oneParamAnalyticDirectionalCoeff_compact_geometric_dot

end Wigner.Supplement51.Parametric
