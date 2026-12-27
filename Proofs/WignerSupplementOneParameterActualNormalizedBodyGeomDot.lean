module
public import WignerSupplementCompactAnalyticDirectionalCoeffGeomDot
public import WignerSupplementOneParameterNormalizedFrameBilinearAdDot

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set Metric Wigner.SupplementPV.AnalyticWordControlDot
open scoped Topology BigOperators ContDiff

/-- Finite sums of actual ordinary Taylor coefficients, not
formal substitutions. This follows by the native iterated
derivative of a finite sum. -/
theorem oneParamOrdinaryTaylorCoeff_finset_sum_vector_dot {I E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset I) (f : I→ℝ→E) (n : ℕ)
    (hf : ∀ i∈s,ContDiffAt ℝ ∞ (f i) 0) :
    ordinaryTaylorCoeffDot (fun t : ℝ=>∑ i∈s,f i t) n=
      ∑ i∈s,ordinaryTaylorCoeffDot (f i) n := by
  unfold ordinaryTaylorCoeffDot
  rw [iteratedDeriv_fun_sum (I:=s) (f:=f) (n:=n) (x:=(0:ℝ))
      (fun i hi=>(hf i hi).of_le (by simp)),Finset.smul_sum]

section Frame
variable {m : ℕ} {f : ℝ→ℝ→Fin m→ℝ} {p : ℝ}
  {B : (Fin m→ℝ)→L[ℝ](Fin m→ℝ)→L[ℝ](Fin m→ℝ)}
  (A : OneParamWordBodyChartDot f p B)

/-- Each true selected weighted coefficient is analytic as
an actual time function on the real chart collar. The parameter
and scale are frozen, including their boundary values. -/
theorem oneParamWordBodyChart_timeCoeff_analytic_dot (k : A.table.indices)
    (δ x t : ℝ) (hδ : δ∈Icc (0:ℝ) 1) (hx : |x-p|≤A.radius) (ht : |t|≤A.radius) :
    AnalyticAt ℝ (fun y : ℝ=>A.coeff k δ y (x-p)) t := by
  have hP : (δ,(t,x-p))∈Icc (0:ℝ) 1 ×ˢ closedBall (0:ℝ×ℝ) A.radius := by
    refine ⟨hδ,?_⟩
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le ht hx
  have hL : AnalyticAt ℝ (fun y : ℝ=>(δ,(y,x-p))) t :=
    analyticAt_const.prod (analyticAt_id.prod analyticAt_const)
  exact (A.analytic_neighborhood k _ hP).comp (f := fun y : ℝ => (δ,(y,x-p))) (x := t) hL

/-- True uniform geometric time-Taylor coefficient bounds for
every scalar in the original finite normalized body representation.
Both the scale and the actual parameter belong to the genuine
compact analytic chart; the bound is uniform in Taylor order. -/
theorem oneParamWordBodyChart_timeCoeff_geometric_dot :
    ∃ C K : ℝ,0≤C ∧ 1≤K ∧ ∀ k : A.table.indices,∀ δ∈Icc (0:ℝ) 1,
      ∀ x : ℝ,|x-p|≤A.radius→∀ n : ℕ,
        ‖ordinaryTaylorCoeffDot (fun t : ℝ=>A.coeff k δ t (x-p)) n‖≤C*K^n := by
  classical
  let P : Set (ℝ×(ℝ×ℝ)) := Icc (0:ℝ) 1 ×ˢ closedBall (0:ℝ×ℝ) A.radius
  let L := oneParamBodyTimeIsoDot.toContinuousLinearMap
  have hP : IsCompact P := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hL : ‖L‖≤1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by
    intro z
    change ‖oneParamBodyTimeIsoDot z‖≤1*‖z‖
    rw [oneParamBodyTimeIsoDot.norm_map,one_mul])
  have hEach (k : A.table.indices) :=
    oneParamAnalyticDirectionalCoeff_compact_geometric_dot
      (fun z : ℝ×(ℝ×ℝ)=>A.coeff k z.1 z.2.1 z.2.2) P hP (A.analytic_neighborhood k) L hL
  choose C K hC hK hBd using hEach
  let C₀ := ∑ k : A.table.indices,C k
  let K₀ := 1+∑ k : A.table.indices,K k
  have hC₀ : 0≤C₀ := Finset.sum_nonneg (fun k _=>hC k)
  have hKsum : 0≤∑ k : A.table.indices,K k :=
    Finset.sum_nonneg (fun k _=>zero_le_one.trans (hK k))
  have hK₀ : 1≤K₀ := by dsimp only [K₀]; linarith
  refine ⟨C₀,K₀,hC₀,hK₀,?_⟩
  intro k δ hδ x hx n
  have hPoint : (δ,((0:ℝ),x-p))∈P := by
    refine ⟨hδ,?_⟩
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_zero]
    exact max_le A.radius_pos.le hx
  have h := hBd k (δ,((0:ℝ),x-p)) hPoint n
  have he : (fun t : ℝ=>
      (fun z : ℝ×(ℝ×ℝ)=>A.coeff k z.1 z.2.1 z.2.2) ((δ,(0,x-p))+L t))=
      fun t=>A.coeff k δ t (x-p) := by
    funext t
    change A.coeff k ((δ,(0,x-p))+oneParamBodyTimeIsoDot t).1
      ((δ,(0,x-p))+oneParamBodyTimeIsoDot t).2.1
      ((δ,(0,x-p))+oneParamBodyTimeIsoDot t).2.2=_
    rw [oneParamBodyTimeIso_translate_dot]
  rw [he] at h
  have hc : C k≤C₀ := Finset.single_le_sum (fun j _=>hC j) (Finset.mem_univ k)
  have hk : K k≤K₀ := by
    have h' := Finset.single_le_sum (fun j _=>zero_le_one.trans (hK j)) (Finset.mem_univ k)
    dsimp only [K₀]
    linarith
  exact h.trans (mul_le_mul hc
    (pow_le_pow_left₀ (zero_le_one.trans (hK k)) hk _) (pow_nonneg (zero_le_one.trans (hK k)) n) hC₀)

/-- Actual normalized Taylor coefficient of the true whole body,
obtained by the fixed frame's literal finite reconstruction. No
derivative of the varying parameter frame appears. -/
theorem oneParamNormalizedBodyInFrame_timeCoeff_exact_dot (δ x : ℝ)
    (F : oneParamWordPointFrameDot A δ x) (hδ : δ∈Icc (0:ℝ) 1)
    (hx : |x-p|≤A.radius) (n : ℕ) :
    ordinaryTaylorCoeffDot (oneParamNormalizedBodyInFrameDot A δ x F) n=
      ∑ k : A.table.indices,ordinaryTaylorCoeffDot (fun t : ℝ=>A.coeff k δ t (x-p)) n • F.coord k := by
  let a := fun k : A.table.indices=>fun t : ℝ=>A.coeff k δ t (x-p) • F.coord k
  have hA (k : A.table.indices) :
      AnalyticAt ℝ (fun t : ℝ=>A.coeff k δ t (x-p)) 0 :=
    oneParamWordBodyChart_timeCoeff_analytic_dot A k δ x 0 hδ hx (by simpa using A.radius_pos.le)
  have hSmooth (k : A.table.indices) : ContDiffAt ℝ ∞ (a k) 0 :=
    ((hA k).smul (show AnalyticAt ℝ (fun _ : ℝ=>F.coord k) 0 from analyticAt_const)).contDiffAt
  change ordinaryTaylorCoeffDot (fun t : ℝ=>∑ k : A.table.indices,a k t) n=_
  rw [oneParamOrdinaryTaylorCoeff_finset_sum_vector_dot Finset.univ a n (fun k _=>hSmooth k)]
  apply Finset.sum_congr rfl
  intro k _
  let L : ℝ→L[ℝ](Fin (oneParamWordPointRankDot A δ x)→ℝ) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (F.coord k)
  exact ordinaryTaylorCoeff_clm_comp_dot L (fun t : ℝ=>A.coeff k δ t (x-p)) n (hA k).contDiffAt

/-- Uniform *geometric* ordinary coefficient bounds on every
actual held frame in one true chart, including all possible
generated ranks, via the original scalar coefficient majorant
and the maximal-frame original coordinates bounded by one. -/
theorem oneParamWordBodyChart_normalizedBody_geometric_dot :
    ∃ C K : ℝ,0≤C ∧ 1≤K ∧ ∀ δ∈Icc (0:ℝ) 1,
      ∀ x : ℝ,|x-p|≤A.radius→∀ F : oneParamWordPointFrameDot A δ x,∀ n : ℕ,
        ‖ordinaryTaylorCoeffDot (oneParamNormalizedBodyInFrameDot A δ x F) n‖≤C*K^n := by
  obtain ⟨C,K,hC,hK,h⟩ := oneParamWordBodyChart_timeCoeff_geometric_dot A
  refine ⟨(Fintype.card A.table.indices:ℝ)*C,K,by positivity,hK,?_⟩
  intro δ hδ x hx F n
  rw [oneParamNormalizedBodyInFrame_timeCoeff_exact_dot A δ x F hδ hx n]
  calc
    _ ≤ ∑ k : A.table.indices,
      ‖ordinaryTaylorCoeffDot (fun t : ℝ=>A.coeff k δ t (x-p)) n • F.coord k‖ := norm_sum_le _ _
    _ ≤ ∑ _k : A.table.indices,C*K^n := by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (F.coord_bound k)).trans (h k δ hδ x hx n)
    _ = _ := by simp [nsmul_eq_mul,mul_assoc]

end Frame

/-- Common geometric ordinary coefficient bounds throughout the
same finite selected compact charts and all actual pointwise
held frames, independent of the numerical generated rank.
The family choice and the derivative coefficient constants
precede every scale, parameter, frame, and Taylor order. -/
theorem oneParamWordBodyChartCompact_normalizedBody_geometric_dot {m : ℕ}
    {f : ℝ→ℝ→Fin m→ℝ}
    {B : (Fin m→ℝ)→L[ℝ](Fin m→ℝ)→L[ℝ](Fin m→ℝ)}
    {K : Set ℝ} (A : OneParamWordBodyChartCompactCoverDot f B K) :
    ∃ C K₀ : ℝ,0≤C ∧ 1≤K₀ ∧ ∀ p∈A.selected,∀ δ∈Icc (0:ℝ) 1,
      ∀ x : ℝ,|x-p.1|≤(A.chart p).radius→
      ∀ F : oneParamWordPointFrameDot (A.chart p) δ x,∀ n : ℕ,
        ‖ordinaryTaylorCoeffDot (oneParamNormalizedBodyInFrameDot (A.chart p) δ x F) n‖≤C*K₀^n := by
  classical
  have hEach (p : K) := oneParamWordBodyChart_normalizedBody_geometric_dot (A.chart p)
  choose C R hC hR hBd using hEach
  let C₀ := ∑ p∈A.selected,C p
  let R₀ := 1+∑ p∈A.selected,R p
  have hC₀ : 0≤C₀ := Finset.sum_nonneg (fun p _=>hC p)
  have hRsum : 0≤∑ p∈A.selected,R p :=
    Finset.sum_nonneg (fun p _=>zero_le_one.trans (hR p))
  have hR₀ : 1≤R₀ := by dsimp only [R₀]; linarith
  refine ⟨C₀,R₀,hC₀,hR₀,?_⟩
  intro p hp δ hδ x hx F n
  have hc : C p≤C₀ := Finset.single_le_sum (fun q _=>hC q) hp
  have hr : R p≤R₀ := by
    have h := Finset.single_le_sum (fun q _=>zero_le_one.trans (hR q)) hp
    dsimp only [R₀]
    linarith
  exact (hBd p δ hδ x hx F n).trans (mul_le_mul hc
    (pow_le_pow_left₀ (zero_le_one.trans (hR p)) hr _) (pow_nonneg (zero_le_one.trans (hR p)) n) hC₀)

#check oneParamOrdinaryTaylorCoeff_finset_sum_vector_dot
#print axioms oneParamOrdinaryTaylorCoeff_finset_sum_vector_dot
#check oneParamWordBodyChart_timeCoeff_analytic_dot
#print axioms oneParamWordBodyChart_timeCoeff_analytic_dot
#check oneParamWordBodyChart_timeCoeff_geometric_dot
#print axioms oneParamWordBodyChart_timeCoeff_geometric_dot
#check oneParamNormalizedBodyInFrame_timeCoeff_exact_dot
#print axioms oneParamNormalizedBodyInFrame_timeCoeff_exact_dot
#check oneParamWordBodyChart_normalizedBody_geometric_dot
#print axioms oneParamWordBodyChart_normalizedBody_geometric_dot
#check oneParamWordBodyChartCompact_normalizedBody_geometric_dot
#print axioms oneParamWordBodyChartCompact_normalizedBody_geometric_dot

end Wigner.Supplement51.Parametric
