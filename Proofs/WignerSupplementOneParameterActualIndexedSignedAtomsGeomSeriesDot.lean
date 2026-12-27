module
public import WignerSupplementOneParameterActualIndexedFrozenHeldFamilyDot
public import WignerSupplementOneParameterActualSignedAtomsGeomSeriesDot

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set Finset Metric Wigner.SupplementPV Wigner.SupplementPV.AnalyticWordControlDot
open scoped Topology Ring BigOperators ContDiff

section Actual
variable {G E X I : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype I]
  (C : PaperLocalAnalyticGroupChartDot G E) {m : ℕ} (e : E≃L[ℝ](Fin m→ℝ))
  (g : X→ℝ→G)

/-- The actual ambient adjoint of the actual jointly analytic line
family is analytic at its true identity base. The real chart
adjoint is transferred only where the actual group point belongs
to the chart source. -/
theorem oneParamGenericCoordinateAd_family_analyticAt_dot
    (K : Set X) (hg : PaperAnalyticGroupFamilyDot C K g) (u : X) (hu : u∈K) :
    AnalyticAt ℝ (fun z : X×ℝ=>oneParamActualCoordinateAdDot C e (g z.1 z.2)) (u,0) := by
  let f := fun z : X×ℝ=>C.chart (g z.1 z.2)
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
  have hEq : (fun z : X×ℝ=>oneParamActualGroupAdDot C (g z.1 z.2))=ᶠ[𝓝 (u,(0:ℝ))]
      (oneParamActualChartAdDot C ∘ f) := by
    filter_upwards [(oneParamActualGroupAd_eq_chart_eventually_dot C).comp_tendsto hT,
      hg.chartLocal u hu] with z hz hs
    change oneParamActualGroupAdDot C (C.chart.symm (C.chart (g z.1 z.2)))=
      oneParamActualChartAdDot C (C.chart (g z.1 z.2)) at hz
    rwa [C.chart.left_inv hs] at hz
  have hA : AnalyticAt ℝ (fun z : X×ℝ=>oneParamActualGroupAdDot C (g z.1 z.2)) (u,0) :=
    hAC.congr hEq.symm
  exact ((oneParamAdCoordinateMapDot e).analyticAt (oneParamActualGroupAdDot C (g u 0))).comp (f:=fun z : X×ℝ => oneParamActualGroupAdDot C (g z.1 z.2)) (x:=(u,0)) hA

/-- The true ambient adjoint is jointly analytic on one common
physical collar, before every actual parameter and scale. -/
theorem oneParamGenericCoordinateAd_family_analytic_collar_dot
    (K : Set X) (hK : IsCompact K) (hg : PaperAnalyticGroupFamilyDot C K g) :
    ∃ s : ℝ,0<s ∧ ∀ u∈K,∀ t : ℝ,|t|≤s→
      AnalyticAt ℝ (fun z : X×ℝ=>oneParamActualCoordinateAdDot C e (g z.1 z.2)) (u,t) := by
  let P := fun z : X×ℝ=>AnalyticAt ℝ
    (fun w : X×ℝ=>oneParamActualCoordinateAdDot C e (g w.1 w.2)) z
  apply Flandrin.Graph.compact_tube (p:=P) hK
  intro u hu
  exact (oneParamGenericCoordinateAd_family_analyticAt_dot C e g K hg u hu).eventually_analyticAt

omit [Fintype I] in
/-- True common analytic collar on EVERY actual held D of the
same indexed original compact family. Pull back its physical
ambient analytic field only at the fixed original parameter,
then use the true fixed synthesis left inverse for analyticity
alone. No inverse norm or moving-frame derivative. -/
theorem oneParamActualIndexedHeldFamily_analytic_collar_dot
    (K : Set X) (hK : IsCompact K) (hg : PaperAnalyticGroupFamilyDot C K g)
    (P : OneParamIndexedFrozenHeldFamilyDot (I:=I) C e g K) :
    ∃ R : ℝ,0<R ∧ R≤P.r ∧ ∀ u : K,∀ δ : ℝ,
      ∀ (F : oneParamWordPointFrameDot (P.chart u) δ 0)
        (D : OneParamActualLineHeldFrameDataDot C e (oneParamFreezeActualFamilyDot g u.1)
          (P.chart u) δ 0 F P.J P.T P.r),
      ∀ t∈Ioo (-R) R,
        AnalyticAt ℝ (oneParamNormalizedBodyInFrameDot (P.chart u) δ 0 F) t ∧
          AnalyticAt ℝ D.R t ∧ AnalyticAt ℝ (fun y=>Ring.inverse (D.R y)) t := by
  obtain ⟨s,hs,hReg⟩ := oneParamGenericCoordinateAd_family_analytic_collar_dot C e g K hK hg
  let R := min P.r s
  refine ⟨R,lt_min P.radius_pos hs,min_le_left _ _,?_⟩
  intro u δ F D t ht
  have htime : |t|≤(P.chart u).radius :=
    (((abs_lt.mpr ht).trans_le (min_le_left P.r s)).le.trans D.radius_le_time).trans D.time_le_chart
  have hFrozen (y : ℝ) (hy : |y|≤s) :
      AnalyticAt ℝ (fun z : ℝ×ℝ=>oneParamActualCoordinateAdDot C e
        (oneParamFreezeActualFamilyDot g u.1 z.1 z.2)) (0,y) := by
    have hL : AnalyticAt ℝ (fun z : ℝ×ℝ=>(u.1,z.2)) (0,y) :=
      analyticAt_const.prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt (0,y))
    exact (hReg u.1 u.2 y hy).comp (f:=fun z : ℝ×ℝ => (u.1,z.2)) (x:=(0,y)) hL
  exact ⟨oneParamNormalizedBodyInFrame_analytic_dot (P.chart u) δ 0 F D.scale_mem htime D.parameter_near,
    oneParamHeldFrame_actual_adjoint_analytic_dot C e (oneParamFreezeActualFamilyDot g u.1)
      (P.chart u) δ 0 F P.J P.T P.r D s hFrozen t ht⟩

/-- The genuine same-held-frame normalized body and both actual
normalized adjoints have uniform geometric ordinary Taylor
coefficients and true analyticity on a common real interval.
The constants depend only on the fixed selected analytic chart
cover and previous common field bounds, not on the actual
parameter, selected chart, scale, numerical rank or frame.
The inverse adjoint recurrence is the actual proved radial
ODE recurrence; the forward field is the actual inverse of
that field on a true identity germ. -/
theorem oneParamActualIndexedHeldFamily_allFields_geometric_dot
    (K : Set X) (hK : IsCompact K) (hg : PaperAnalyticGroupFamilyDot C K g)
    (P : OneParamIndexedFrozenHeldFamilyDot (I:=I) C e g K)
    (Q : OneParamIndexedFrozenCoeffGeometryDot P) :
    ∃ s C₀ R₀ : ℝ,0<s ∧ s≤P.r ∧ 0≤C₀ ∧ 1≤R₀ ∧
      ∀ u : K,∀ δ∈Icc (0:ℝ) 1,
        ∀ (F : oneParamWordPointFrameDot (P.chart u) δ 0)
          (D : OneParamActualLineHeldFrameDataDot C e (oneParamFreezeActualFamilyDot g u.1) (P.chart u) δ 0 F P.J P.T P.r),
        let v := oneParamNormalizedBodyInFrameDot (P.chart u) δ 0 F
        let U := fun t=>Ring.inverse (D.R t)
        (∀ t∈Ioo (-s) s,AnalyticAt ℝ v t ∧ AnalyticAt ℝ D.R t ∧ AnalyticAt ℝ U t) ∧
        ∀ n : ℕ,‖ordinaryTaylorCoeffDot v n‖≤C₀*R₀^n ∧
          ‖ordinaryTaylorCoeffDot D.R n‖≤C₀*R₀^n ∧
          ‖ordinaryTaylorCoeffDot U n‖≤C₀*R₀^n := by
  obtain ⟨s,hs,hsr,hAnal⟩ := oneParamActualIndexedHeldFamily_analytic_collar_dot C e g K hK hg P
  let C₁ := (P.wordCount:ℝ)*Q.C₀
  let K₁ := Q.K₀
  have hC₁ : 0≤C₁ := mul_nonneg (Nat.cast_nonneg _) Q.nonnegative
  have hK₁ : 1≤K₁ := Q.geometric
  let H := (m:ℝ)^2*P.J 0
  have hH : 0≤H := mul_nonneg (sq_nonneg _) (P.jet_nonnegative 0)
  obtain ⟨C₂,K₂,hC₂,hK₂,hGeom⟩ :=
    oneParamRadialAdjointGeom_all_ranks_dot m hH hC₁ hK₁
  let C₀ := max C₁ C₂
  let R₀ := max K₁ K₂
  have hC₀ : 0≤C₀ := hC₁.trans (le_max_left _ _)
  refine ⟨s,C₀,R₀,hs,hsr,hC₀,hK₁.trans (le_max_left _ _),?_⟩
  intro u δ hδ F D
  let v := oneParamNormalizedBodyInFrameDot (P.chart u) δ 0 F
  let U := fun t=>Ring.inverse (D.R t)
  let B := oneParamNormalizedFrameBilinearDot (P.chart u) δ 0 F
  let d := oneParamWordPointRankDot (P.chart u) δ 0
  have hd : d≤m := oneParamFiniteSpanRank_le_fin_dot
    (oneParamWordBodyChartScaledColumnDot (P.chart u) δ 0)
  have hb : ‖B‖≤H := by
    have h := oneParamFrameBilinearFromCoeffs_norm_le_dot
      (oneParamNormalizedBracketInFrameDot (P.chart u) δ 0 F) (P.jet_nonnegative 0) D.bracket_bound
    exact h.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (show (d:ℝ)≤m by exact_mod_cast hd) 2) (P.jet_nonnegative 0))
  have hZero : (0:ℝ)∈Ioo (-s) s := ⟨by linarith,hs⟩
  have ha := hAnal u δ F D
  have hv : ContDiffAt ℝ ∞ v 0 := (ha 0 hZero).1.contDiffAt
  have hV' (n : ℕ) : ‖ordinaryTaylorCoeffDot v n‖≤C₁*K₁^n :=
    OneParamIndexedFrozenCoeffGeometryDot.normalizedBody_bound P Q u δ hδ F n
  have hRad (n : ℕ) : ‖ordinaryTaylorCoeffDot (fun t : ℝ=>t • v t) n‖≤C₁*K₁^n := by
    cases n with
    | zero => simpa only [ordinaryTaylorCoeff_zero_dot,zero_smul,norm_zero,pow_zero,mul_one] using hC₁
    | succ n =>
      rw [oneParamOrdinaryTaylorCoeff_radial_succ_dot v hv n]
      exact (hV' n).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK₁ (Nat.le_succ n)) hC₁)
  let W : OneParamRadialAdjointGeomDatumDot d H C₁ K₁ :=
    ⟨B,(fun t=>t • v t),U,hb,hRad,
      oneParamHeldFrame_actual_radial_adjoint_coeff_dot C e (oneParamFreezeActualFamilyDot g u.1) (P.chart u) δ 0 F P.J P.T P.r D,
      (ha 0 hZero).2.2,D.inverse_zero⟩
  have hForward : (fun t=>Ring.inverse (U t))=ᶠ[𝓝 (0:ℝ)] D.R := by
    have h0 : (0:ℝ)∈Ioo (-P.r) P.r := ⟨by linarith [P.radius_pos],P.radius_pos⟩
    filter_upwards [isOpen_Ioo.mem_nhds h0] with t ht
    have hUnit : IsUnit (D.R t) :=
      ⟨⟨D.R t,Ring.inverse (D.R t),D.inverse_right t ht,D.inverse_left t ht⟩,rfl⟩
    exact Ring.inverse_inverse hUnit
  refine ⟨ha,?_⟩
  intro n
  have hG := hGeom d hd W n
  have hU : ‖ordinaryTaylorCoeffDot U n‖≤C₂*K₂^n := hG.1
  have hR : ‖ordinaryTaylorCoeffDot D.R n‖≤C₂*K₂^n := by
    rw [←ordinaryTaylorCoeff_congr_dot hForward n]
    exact hG.2
  have h₁ : C₁*K₁^n≤C₀*R₀^n :=
    mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (zero_le_one.trans hK₁) (le_max_left _ _) _)
      (by positivity) hC₀
  have h₂ : C₂*K₂^n≤C₀*R₀^n :=
    mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ (zero_le_one.trans hK₂) (le_max_right _ _) _)
      (by positivity) hC₀
  exact ⟨(hV' n).trans h₁,hR.trans h₂,hU.trans h₂⟩

/-- One true common analytic radius and geometric coefficient
box for every literal signed contracted atom of the actual
held family, with both atom series agreeing with the actual
fields on that very interval. This is chosen before the
outer word clocks and the sampled mesh, and works even when
the actual generated rank drops. -/
theorem oneParamActualIndexedHeldFamily_signedAtoms_series_dot
    (K : Set X) (hK : IsCompact K) (hg : PaperAnalyticGroupFamilyDot C K g)
    (P : OneParamIndexedFrozenHeldFamilyDot (I:=I) C e g K)
    (Q : OneParamIndexedFrozenCoeffGeometryDot P) :
    ∃ s C₀ K₀ : ℝ,0<s ∧ s≤P.r ∧ 0≤C₀ ∧ 1≤K₀ ∧ s≤1/(2*K₀) ∧
      ∀ u : K,∀ δ∈Icc (0:ℝ) 1,
        ∀ (F : oneParamWordPointFrameDot (P.chart u) δ 0)
          (D : OneParamActualLineHeldFrameDataDot C e (oneParamFreezeActualFamilyDot g u.1) (P.chart u) δ 0 F P.J P.T P.r),
        ∀ b : Bool,∀ a∈Icc (0:ℝ) 1,
        let U := fun t=>Ring.inverse (D.R t)
        let v := oneParamNormalizedBodyInFrameDot (P.chart u) δ 0 F
        let A₀ := oneParamContractedAdjointAtomDot D.R U b a
        let w₀ := oneParamContractedRightBodyAtomDot D.R v b a
        (∀ n,‖ordinaryTaylorCoeffDot A₀ n‖≤C₀*K₀^n ∧
          ‖ordinaryTaylorCoeffDot w₀ n‖≤C₀*K₀^n) ∧
        ∀ t∈Ioo (-s) s,
          (paperScalarCoefficientFormalSeriesDot (ordinaryTaylorCoeffDot A₀)).sum t=A₀ t ∧
          (paperScalarCoefficientFormalSeriesDot (ordinaryTaylorCoeffDot w₀)).sum t=w₀ t := by
  obtain ⟨S,C₁,K₁,hS,hSr,hC₁,hK₁,hFields⟩ :=
    oneParamActualIndexedHeldFamily_allFields_geometric_dot C e g K hK hg P Q
  obtain ⟨C₀,K₀,hC₀,hK₀,hAtoms⟩ :=
    oneParamSignedContractedAtoms_all_ranks_geometric_dot m hC₁ hK₁
  let s := min S (1/(2*K₀))
  have hs : 0<s := lt_min hS (by positivity)
  have hsS : s≤S := min_le_left _ _
  have hsHalf : s≤1/(2*K₀) := min_le_right _ _
  have hKpos : 0<K₀ := zero_lt_one.trans_le hK₀
  have hHalf : 1/(2*K₀)≤K₀⁻¹ := by
    apply (div_le_iff₀ (by positivity : 0<2*K₀)).mpr
    calc
      (1:ℝ)≤2 := by norm_num
      _ = K₀⁻¹*(2*K₀) := by rw [show K₀⁻¹*(2*K₀)=2*(K₀⁻¹*K₀) by ring,
        inv_mul_cancel₀ hKpos.ne',mul_one]
  have hsK := hsHalf.trans hHalf
  refine ⟨s,C₀,K₀,hs,hsS.trans hSr,hC₀,hK₀,hsHalf,?_⟩
  intro u δ hδ F D b a ha
  let U := fun t=>Ring.inverse (D.R t)
  let v := oneParamNormalizedBodyInFrameDot (P.chart u) δ 0 F
  let d := oneParamWordPointRankDot (P.chart u) δ 0
  let A₀ := oneParamContractedAdjointAtomDot D.R U b a
  let w₀ := oneParamContractedRightBodyAtomDot D.R v b a
  obtain ⟨hAnal,hGeo⟩ := hFields u δ hδ F D
  have h0 : (0:ℝ)∈Ioo (-S) S := ⟨by linarith,hS⟩
  have hh := hAnal 0 h0
  let W : OneParamThreeFieldGeomDatumDot d C₁ K₁ :=
    ⟨v,D.R,U,hh.1,hh.2.1,hh.2.2,fun n=>(hGeo n).1,fun n=>(hGeo n).2.1,fun n=>(hGeo n).2.2⟩
  have hd : d≤m := oneParamFiniteSpanRank_le_fin_dot
    (oneParamWordBodyChartScaledColumnDot (P.chart u) δ 0)
  have hB (n : ℕ) : ‖ordinaryTaylorCoeffDot A₀ n‖≤C₀*K₀^n ∧
      ‖ordinaryTaylorCoeffDot w₀ n‖≤C₀*K₀^n := hAtoms d hd W b a ha n
  have hA (t : ℝ) (ht : t∈Ioo (-s) s) : AnalyticAt ℝ A₀ t ∧ AnalyticAt ℝ w₀ t := by
    have hClock : a*t∈Ioo (-S) S := by
      apply abs_lt.mp
      rw [abs_mul,abs_of_nonneg ha.1]
      exact ((mul_le_of_le_one_left (abs_nonneg _) ha.2).trans_lt (abs_lt.mpr ht)).trans_le hsS
    have h := hAnal (a*t) hClock
    exact oneParamContractedAtoms_analytic_dot D.R U v b a t h.1 h.2.1 h.2.2
  refine ⟨hB,?_⟩
  intro t ht
  exact ⟨oneParamActualGeomSeries_on_fixed_interval_dot A₀ s C₀ K₀ hs hC₀ hK₀ hsK
      (fun y hy=>(hA y hy).1) (fun n=>(hB n).1) t ht,
    oneParamActualGeomSeries_on_fixed_interval_dot w₀ s C₀ K₀ hs hC₀ hK₀ hsK
      (fun y hy=>(hA y hy).2) (fun n=>(hB n).2) t ht⟩


end Actual

#check oneParamGenericCoordinateAd_family_analyticAt_dot
#print axioms oneParamGenericCoordinateAd_family_analyticAt_dot
#check oneParamGenericCoordinateAd_family_analytic_collar_dot
#print axioms oneParamGenericCoordinateAd_family_analytic_collar_dot
#check oneParamActualIndexedHeldFamily_analytic_collar_dot
#print axioms oneParamActualIndexedHeldFamily_analytic_collar_dot
#check oneParamActualIndexedHeldFamily_allFields_geometric_dot
#print axioms oneParamActualIndexedHeldFamily_allFields_geometric_dot
#check oneParamActualIndexedHeldFamily_signedAtoms_series_dot
#print axioms oneParamActualIndexedHeldFamily_signedAtoms_series_dot

end Wigner.Supplement51.Parametric
