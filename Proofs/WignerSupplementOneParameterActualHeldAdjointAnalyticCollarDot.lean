module
public import WignerSupplementOneParameterActualCompactHeldFrameWordDataDot
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set Wigner.SupplementPV
open scoped Topology ContDiff

/-- A pointwise fixed finite-dimensional injective synthesis
has a continuous linear left inverse. No uniform conditioning
of this left inverse is needed or asserted. -/
theorem oneParamFixedSynthesis_leftInverse_exists_dot {n m : ℕ}
    (S : (Fin n→ℝ)→L[ℝ](Fin m→ℝ)) (hS : Function.Injective S) :
    ∃ L : (Fin m→ℝ)→L[ℝ](Fin n→ℝ),∀ v,L (S v)=v := by
  obtain ⟨q,hq⟩ := S.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hS)
  refine ⟨q.toContinuousLinearMap,?_⟩
  intro v
  exact LinearMap.ext_iff.mp hq v

/-- Pull an actual ambient adjoint through a fixed injective
synthesis and one of its fixed continuous left inverses.
This is only used for actual analyticity of the normalized
adjoint; none of the uniform estimates use the inverse norm. -/
def oneParamFixedFrameAdjointPullbackDot {n m : ℕ}
    (S : (Fin n→ℝ)→L[ℝ](Fin m→ℝ)) (L : (Fin m→ℝ)→L[ℝ](Fin n→ℝ)) :
    ((Fin m→ℝ)→L[ℝ](Fin m→ℝ))→L[ℝ]((Fin n→ℝ)→L[ℝ](Fin n→ℝ)) :=
  (ContinuousLinearMap.postcomp (Fin n→ℝ) L).comp
    (ContinuousLinearMap.precomp (Fin m→ℝ) S)

theorem oneParamFixedFrameAdjointPullback_apply_dot {n m : ℕ}
    (S : (Fin n→ℝ)→L[ℝ](Fin m→ℝ)) (L : (Fin m→ℝ)→L[ℝ](Fin n→ℝ))
    (A : (Fin m→ℝ)→L[ℝ](Fin m→ℝ)) (v : Fin n→ℝ) :
    oneParamFixedFrameAdjointPullbackDot S L A v=L (A (S v)) := rfl

section Actual
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E) {m : ℕ} (e : E ≃L[ℝ] (Fin m→ℝ))
  (g : ℝ→ℝ→G)

/-- The actual ambient adjoint of the actual jointly analytic line
family is analytic at its true identity base. The real chart
adjoint is transferred only where the actual group point belongs
to the chart source. -/
theorem oneParamActualCoordinateAd_family_analyticAt_dot
    (K : Set ℝ) (hg : PaperAnalyticGroupFamilyDot C K g) (u : ℝ) (hu : u∈K) :
    AnalyticAt ℝ (fun z : ℝ×ℝ=>oneParamActualCoordinateAdDot C e (g z.1 z.2)) (u,0) := by
  let f := fun z : ℝ×ℝ=>C.chart (g z.1 z.2)
  have hf : AnalyticAt ℝ f (u,0) := hg.analytic u hu
  have hf₀ : f (u,0)=0 := by
    change C.chart (g u 0)=0
    rw [hg.identity u hu,C.chart_one]
  have hT : Tendsto f (𝓝 (u,(0:ℝ))) (𝓝 (0:E)) := by
    have h := hf.continuousAt.tendsto
    rwa [hf₀] at h
  have hc : AnalyticAt ℝ (oneParamActualChartAdDot C) (f (u,0)) := by
    rw [hf₀]
    exact oneParamActualChartAd_analytic_dot C
  have hAC := hc.comp hf
  have hEq : (fun z : ℝ×ℝ=>oneParamActualGroupAdDot C (g z.1 z.2))=ᶠ[𝓝 (u,(0:ℝ))]
      (oneParamActualChartAdDot C ∘ f) := by
    filter_upwards [(oneParamActualGroupAd_eq_chart_eventually_dot C).comp_tendsto hT,
      hg.chartLocal u hu] with z hz hs
    change oneParamActualGroupAdDot C (C.chart.symm (C.chart (g z.1 z.2)))=
      oneParamActualChartAdDot C (C.chart (g z.1 z.2)) at hz
    rwa [C.chart.left_inv hs] at hz
  have hA : AnalyticAt ℝ (fun z : ℝ×ℝ=>oneParamActualGroupAdDot C (g z.1 z.2)) (u,0) :=
    hAC.congr hEq.symm
  exact ((oneParamAdCoordinateMapDot e).analyticAt (oneParamActualGroupAdDot C (g u 0))).comp (f := fun z : ℝ×ℝ=>oneParamActualGroupAdDot C (g z.1 z.2)) (x := (u,0)) hA

/-- The true ambient adjoint is jointly analytic on one common
physical collar, before every actual parameter and scale. -/
theorem oneParamActualCoordinateAd_family_analytic_collar_dot
    (K : Set ℝ) (hK : IsCompact K) (hg : PaperAnalyticGroupFamilyDot C K g) :
    ∃ s : ℝ,0<s ∧ ∀ u∈K,∀ t : ℝ,|t|≤s→
      AnalyticAt ℝ (fun z : ℝ×ℝ=>oneParamActualCoordinateAdDot C e (g z.1 z.2)) (u,t) := by
  let P := fun z : ℝ×ℝ=>AnalyticAt ℝ
    (fun w : ℝ×ℝ=>oneParamActualCoordinateAdDot C e (g w.1 w.2)) z
  apply Flandrin.Graph.compact_tube (p:=P) hK
  intro u hu
  exact (oneParamActualCoordinateAd_family_analyticAt_dot C e g K hg u hu).eventually_analyticAt

variable {p : ℝ}
  (A : OneParamWordBodyChartDot (oneParamLineBodyCoordinateDot C g e.toContinuousLinearMap) p
    (oneParamActualChartCoordinateBracketDot C e))
  (δ u : ℝ) (F : oneParamWordPointFrameDot A δ u) (J : ℕ→ℝ) (T r : ℝ)

/-- Analyticity of both genuinely held normalized adjoints on
the actual common collar. The previously proved physical
intertwining identifies the actual R with a pointwise fixed
linear pullback of the true ambient group adjoint. Its inverse
is analytic at genuine units. No bound on an inverse frame,
and no assumption of analytic dependence of that frame on the
parameter, appears in this proof. -/
theorem oneParamHeldFrame_actual_adjoint_analytic_dot
    (D : OneParamActualLineHeldFrameDataDot C e g A δ u F J T r)
    (s : ℝ) (hReg : ∀ y : ℝ,|y|≤s→AnalyticAt ℝ
      (fun z : ℝ×ℝ=>oneParamActualCoordinateAdDot C e (g z.1 z.2)) (u,y))
    (t : ℝ) (ht : t∈Ioo (-(min r s)) (min r s)) :
    AnalyticAt ℝ D.R t ∧ AnalyticAt ℝ (fun y=>Ring.inverse (D.R y)) t := by
  let S := oneParamNormalizedFrameReconstructDot A δ u F
  let n := oneParamWordPointRankDot A δ u
  obtain ⟨L,hL⟩ := oneParamFixedSynthesis_leftInverse_exists_dot S
    (oneParamNormalizedFrameReconstruct_injective_dot A δ u F)
  let Pull := oneParamFixedFrameAdjointPullbackDot S L
  let Q := fun y : ℝ=>oneParamActualCoordinateAdDot C e (g u (δ*y))
  have htR : t∈Ioo (-r) r := abs_lt.mp ((abs_lt.mpr ht).trans_le (min_le_left _ _))
  have htS : |t|≤s := ((abs_lt.mpr ht).trans_le (min_le_right _ _)).le
  have hPhysical : |δ*t|≤s := by
    rw [abs_mul,abs_of_nonneg D.scale_mem.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) D.scale_mem.2).trans htS
  have hMap : AnalyticAt ℝ (fun y : ℝ=>(u,δ*y)) t :=
    analyticAt_const.prod (analyticAt_const.mul analyticAt_id)
  have hQ : AnalyticAt ℝ Q t := (hReg (δ*t) hPhysical).comp (f := fun y : ℝ=>(u,δ*y)) (x := t) hMap
  have hEq : D.R=ᶠ[𝓝 t] (fun y : ℝ=>Pull (Q y)) := by
    filter_upwards [isOpen_Ioo.mem_nhds htR] with y hy
    apply ContinuousLinearMap.ext
    intro v
    have h := DFunLike.congr_fun (D.adjoint_both y hy).1 v
    change Q y (S v)=S (D.R y v) at h
    change D.R y v=L (Q y (S v))
    rw [h,hL]
  have hA : AnalyticAt ℝ (fun y : ℝ=>Pull (Q y)) t := (Pull.analyticAt (Q t)).comp hQ
  have hR : AnalyticAt ℝ D.R t := hA.congr hEq.symm
  let z : ((Fin n→ℝ)→L[ℝ](Fin n→ℝ))ˣ :=
    ⟨D.R t,Ring.inverse (D.R t),(D.inverse_right t htR),(D.inverse_left t htR)⟩
  have hI : AnalyticAt ℝ Ring.inverse (D.R t) := analyticAt_inverse (𝕜:=ℝ) z
  exact ⟨hR,hI.comp hR⟩

end Actual

section Compact
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E) {m : ℕ} (e : E ≃L[ℝ] (Fin m→ℝ))
  (g : ℝ→ℝ→G)

/-- Common true analyticity of the actual held normalized body,
forward adjoint, and inverse adjoint, at every real time in
one fixed smaller interval. The common radius is chosen from
the actual compact family and the previous common held-frame
radius, before all parameters, selected charts, scales, ranks
and fixed frames. No compactness of the set of frames is needed. -/
theorem oneParamActualHeldFamily_analytic_collar_dot
    (K : Set ℝ) (hK : IsCompact K) (hg : PaperAnalyticGroupFamilyDot C K g)
    (r : ℝ) (hr : 0<r) :
    ∃ R : ℝ,0<R ∧ R≤r ∧ ∀ u∈K,∀ {p : ℝ}
      (A : OneParamWordBodyChartDot (oneParamLineBodyCoordinateDot C g e.toContinuousLinearMap) p
        (oneParamActualChartCoordinateBracketDot C e))
      (δ : ℝ) (F : oneParamWordPointFrameDot A δ u) (J : ℕ→ℝ) (T : ℝ)
      (D : OneParamActualLineHeldFrameDataDot C e g A δ u F J T r),
      ∀ t∈Ioo (-R) R,
        AnalyticAt ℝ (oneParamNormalizedBodyInFrameDot A δ u F) t ∧
          AnalyticAt ℝ D.R t ∧ AnalyticAt ℝ (fun y=>Ring.inverse (D.R y)) t := by
  obtain ⟨s,hs,hReg⟩ := oneParamActualCoordinateAd_family_analytic_collar_dot C e g K hK hg
  let R := min r s
  refine ⟨R,lt_min hr hs,min_le_left _ _,?_⟩
  intro u hu p A δ F J T D t ht
  have htime : |t|≤A.radius :=
    (((abs_lt.mpr ht).trans_le (min_le_left r s)).le.trans D.radius_le_time).trans D.time_le_chart
  exact ⟨oneParamNormalizedBodyInFrame_analytic_dot A δ u F D.scale_mem htime D.parameter_near,
    oneParamHeldFrame_actual_adjoint_analytic_dot C e g A δ u F J T r D s (hReg u hu) t ht⟩

end Compact

#check oneParamFixedSynthesis_leftInverse_exists_dot
#print axioms oneParamFixedSynthesis_leftInverse_exists_dot
#check oneParamFixedFrameAdjointPullbackDot
#print axioms oneParamFixedFrameAdjointPullbackDot
#check oneParamFixedFrameAdjointPullback_apply_dot
#print axioms oneParamFixedFrameAdjointPullback_apply_dot
#check oneParamActualCoordinateAd_family_analyticAt_dot
#print axioms oneParamActualCoordinateAd_family_analyticAt_dot
#check oneParamActualCoordinateAd_family_analytic_collar_dot
#print axioms oneParamActualCoordinateAd_family_analytic_collar_dot
#check oneParamHeldFrame_actual_adjoint_analytic_dot
#print axioms oneParamHeldFrame_actual_adjoint_analytic_dot
#check oneParamActualHeldFamily_analytic_collar_dot
#print axioms oneParamActualHeldFamily_analytic_collar_dot

end Wigner.Supplement51.Parametric
