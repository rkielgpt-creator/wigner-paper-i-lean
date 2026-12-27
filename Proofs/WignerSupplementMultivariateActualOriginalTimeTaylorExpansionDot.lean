module
public import WignerSupplementMultivariateActualTimeTaylorDerivativeDot

@[expose] public section

namespace Wigner.SupplementPV.AnalyticGerms

open Filter
open scoped BigOperators ENNReal NNReal Topology Classical

/-- Literal normalized ordinary time derivative of the original joint
function, component by component, at the true parameter point. -/
noncomputable def paperMultiOriginalTimeTaylorCoeffDot {n m : ℕ}
    (f : (Fin (1+n)→ℝ)→(Fin m→ℝ)) (d : ℕ) (y : Fin n→ℝ) : Fin m→ℝ :=
  fun j => ((d.factorial:ℝ)⁻¹) •
    iteratedDeriv d (fun t : ℝ => f (Fin.append (fun _ : Fin 1 => t) y) j) 0

/-- Transfer the actual time coefficient identity to the original
analytic function on a common parameter collar, rather than merely
to a chosen power-series representative. A single positive radius
works for every derivative order and every parameter point. -/
theorem paperMultiOriginalTimeTaylorCoeff_common_collar_dot {n m : ℕ}
    (f : (Fin (1+n)→ℝ)→(Fin m→ℝ))
    (a : PaperMultiTermDot (1+n) m→ℝ)
    (ha : paperMultiConvergentArrayDot a) (he : f=ᶠ[𝓝 0]paperMultiVectorEvalDot a) :
    ∃ ρ : ℝ,0<ρ ∧ ∀ y : Fin n→ℝ,‖y‖<ρ → ∀ d : ℕ,
      paperMultiOriginalTimeTaylorCoeffDot f d y =
        paperMultiVectorEvalDot (paperMultiTimeSliceArrayDot (paperMultiOneTimeDegreeDot d) a) y := by
  obtain ⟨r,hr,hS⟩ := ha
  have hMem : {x : Fin (1+n)→ℝ | f x=paperMultiVectorEvalDot a x}∈𝓝 0 := he
  obtain ⟨R,hR,hEq⟩ := Metric.mem_nhds_iff.mp hMem
  let ρ := min r R
  have hρ : 0<ρ := lt_min hr hR
  refine ⟨ρ,hρ,?_⟩
  intro y hy d
  funext j
  have hyR : ‖y‖<R := hy.trans_le (min_le_right _ _)
  have hyr : ‖y‖≤r := hy.le.trans (min_le_left _ _)
  have hG : (fun t : ℝ => f (Fin.append (fun _ : Fin 1 => t) y) j)=ᶠ[𝓝 0]
      (fun t : ℝ => paperMultiVectorEvalDot a (Fin.append (fun _ : Fin 1 => t) y) j) := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hρ] with t ht
    have ht' : ‖t‖<ρ := by simpa only [Metric.mem_ball,dist_zero_right] using ht
    have hT : ‖(fun _ : Fin 1 => t)‖<R :=
      (pi_norm_lt_iff hR).2 (fun _ => ht'.trans_le (min_le_right _ _))
    have hx : Fin.append (fun _ : Fin 1 => t) y∈Metric.ball 0 R := by
      simpa only [Metric.mem_ball,dist_zero_right] using
        paperMultiAppendPoint_norm_lt_dot _ _ R hR hT hyR
    exact congrFun (hEq hx) j
  let r₀ : ℝ≥0 := ⟨r,hr.le⟩
  have hr₀ : 0<r₀ := hr
  change ((d.factorial:ℝ)⁻¹) • iteratedDeriv d
      (fun t : ℝ => f (Fin.append (fun _ : Fin 1 => t) y) j) 0 =
    paperMultiActualScalarTimeSliceCoeffDot a y j d
  rw [Filter.EventuallyEq.iteratedDeriv_eq d hG]
  exact paperMultiActualScalarTimeSlice_iteratedDeriv_dot a r₀ hr₀ hS y hyr j d

theorem paperMultiOriginalTimeTaylorCoeff_analytic_dot {n m : ℕ}
    (f : (Fin (1+n)→ℝ)→(Fin m→ℝ)) (hf : AnalyticAt ℝ f 0) (d : ℕ) :
    AnalyticAt ℝ (paperMultiOriginalTimeTaylorCoeffDot f d) 0 := by
  obtain ⟨a,ha,he⟩ := paperMultiAnalyticAt_vector_coeff_exists_dot f hf
  obtain ⟨ρ,hρ,hEq⟩ := paperMultiOriginalTimeTaylorCoeff_common_collar_dot f a ha he
  have h := paperMultiVectorEval_analyticAt_dot
    (paperMultiTimeSliceArrayDot (paperMultiOneTimeDegreeDot d) a)
    (paperMultiDegreeSlice_convergent_dot _ _ ha)
  apply h.congr
  filter_upwards [Metric.ball_mem_nhds (0:(Fin n→ℝ)) hρ] with y hy
  exact (hEq y (by simpa only [Metric.mem_ball,dist_zero_right] using hy) d).symm

theorem paperMultiOneTimeDegree_eq_dot (a : PaperMultiExponentDot 1) :
    a=paperMultiOneTimeDegreeDot (a 0) :=
  (paperMultiOneTimeDegreeEquivDot.right_inv a).symm

/-- Actual one-time-variable analytic expansion with arbitrary finite
real parameter dimension. Finitely many of the ORIGINAL ordinary time
Taylor coefficients, each multiplied by the literal t^d and an actual
analytic scalar joint coefficient, represent the original function on
one common product collar. This is the literal analytic form of
Stein–Street §9.1 in the single-time case, including arbitrary rank drop. -/
theorem paperMultiAnalyticJoint_finite_actual_timeTaylor_expansion_dot {n m : ℕ}
    (f : (Fin (1+n)→ℝ)→(Fin m→ℝ)) (hf : AnalyticAt ℝ f 0) :
    ∃ (ρ : ℝ) (L : List ((PaperMultiExponentDot (1+n)→ℝ)×PaperMultiExponentDot 1)),
      0<ρ ∧
      (∀ p∈L,AnalyticAt ℝ (paperMultiScalarEvalDot p.1) 0) ∧
      (∀ d : ℕ,AnalyticAt ℝ (paperMultiOriginalTimeTaylorCoeffDot f d) 0) ∧
      ∀ (t : ℝ) (y : Fin n→ℝ),‖t‖<ρ → ‖y‖<ρ →
        f (Fin.append (fun _ : Fin 1 => t) y)=
          (L.map (fun p => paperMultiScalarEvalDot p.1 (Fin.append (fun _ : Fin 1 => t) y) •
            (t^(p.2 0) • paperMultiOriginalTimeTaylorCoeffDot f (p.2 0) y))).sum := by
  obtain ⟨a,ha,he,_,L,hL,hExp⟩ :=
    paperMultiAnalyticJoint_finite_original_slice_expansion_dot (s:=1) (n:=n) f hf
  obtain ⟨ρ₀,hρ₀,hCoeff⟩ := paperMultiOriginalTimeTaylorCoeff_common_collar_dot f a ha he
  have hMem : {x : Fin (1+n)→ℝ | f x=
      (L.map (fun p => paperMultiScalarEvalDot p.1 x •
        (paperMultiMonomialDot p.2 (paperMultiTimePointDot x) •
          paperMultiVectorEvalDot (paperMultiTimeSliceArrayDot p.2 a)
            (paperMultiParameterPointDot x)))).sum}∈𝓝 0 := hExp
  obtain ⟨R,hR,hEq⟩ := Metric.mem_nhds_iff.mp hMem
  let ρ := min ρ₀ R
  have hρ : 0<ρ := lt_min hρ₀ hR
  refine ⟨ρ,L,hρ,hL,paperMultiOriginalTimeTaylorCoeff_analytic_dot f hf,?_⟩
  intro t y ht hy
  let x := Fin.append (fun _ : Fin 1 => t) y
  have hT : ‖(fun _ : Fin 1 => t)‖<R :=
    (pi_norm_lt_iff hR).2 (fun _ => ht.trans_le (min_le_right _ _))
  have hx : x∈Metric.ball 0 R := by
    simpa only [Metric.mem_ball,dist_zero_right,x] using
      paperMultiAppendPoint_norm_lt_dot (fun _ : Fin 1 => t) y R hR hT (hy.trans_le (min_le_right _ _))
  have hE := hEq hx
  change f x=(L.map (fun p => paperMultiScalarEvalDot p.1 x •
    (paperMultiMonomialDot p.2 (paperMultiTimePointDot x) •
      paperMultiVectorEvalDot (paperMultiTimeSliceArrayDot p.2 a)
        (paperMultiParameterPointDot x)))).sum at hE
  change f x=(L.map (fun p => paperMultiScalarEvalDot p.1 x •
    (t^(p.2 0) • paperMultiOriginalTimeTaylorCoeffDot f (p.2 0) y))).sum
  rw [hE]
  have hxT : paperMultiTimePointDot x=(fun _ : Fin 1 => t) :=
    funext (Fin.append_left (fun _ : Fin 1 => t) y)
  have hxY : paperMultiParameterPointDot x=y :=
    funext (Fin.append_right (fun _ : Fin 1 => t) y)
  congr 1
  apply List.map_congr_left
  intro p hp
  have hMono : paperMultiMonomialDot p.2 (paperMultiTimePointDot x)=t^(p.2 0) := by
    rw [hxT,← paperMultiOneTimeDegree_monomial_dot (p.2 0) t,← paperMultiOneTimeDegree_eq_dot p.2]
  have hSlice : paperMultiVectorEvalDot (paperMultiTimeSliceArrayDot p.2 a)
      (paperMultiParameterPointDot x)=paperMultiOriginalTimeTaylorCoeffDot f (p.2 0) y := by
    rw [hxY]
    calc
      _ = paperMultiVectorEvalDot (paperMultiTimeSliceArrayDot (paperMultiOneTimeDegreeDot (p.2 0)) a) y :=
        congrArg (fun u => paperMultiVectorEvalDot (paperMultiTimeSliceArrayDot u a) y)
          (paperMultiOneTimeDegree_eq_dot p.2)
      _ = _ := (hCoeff y (hy.trans_le (min_le_left _ _)) (p.2 0)).symm
  rw [hMono,hSlice]

#print axioms paperMultiOriginalTimeTaylorCoeff_common_collar_dot
#print axioms paperMultiOriginalTimeTaylorCoeff_analytic_dot
#print axioms paperMultiOneTimeDegree_eq_dot
#print axioms paperMultiAnalyticJoint_finite_actual_timeTaylor_expansion_dot

end Wigner.SupplementPV.AnalyticGerms
