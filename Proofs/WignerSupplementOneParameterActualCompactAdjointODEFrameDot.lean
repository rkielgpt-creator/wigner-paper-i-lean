module
public import WignerSupplementOneParameterOperatorODEReconstructionDot
public import WignerSupplementOneParameterActualGroupAdjointLawDot
public import SupplementGraphStripWindow
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set Wigner.SupplementPV
open scoped Topology BigOperators

section Coordinates
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E)

/-- Change of coordinates on the actual adjoint operator in the
*fixed ambient* finite tangent space. This is a continuous linear
operation on operator space, not a varying frame inverse. -/
def oneParamAdCoordinateMapDot {m : ℕ} (e : E ≃L[ℝ] (Fin m→ℝ)) :
    (E→L[ℝ] E) →L[ℝ] ((Fin m→ℝ)→L[ℝ] (Fin m→ℝ)) :=
  (ContinuousLinearMap.postcomp (Fin m→ℝ) e.toContinuousLinearMap).comp
    (ContinuousLinearMap.precomp E e.symm.toContinuousLinearMap)

def oneParamActualCoordinateAdDot {m : ℕ} (e : E ≃L[ℝ] (Fin m→ℝ)) (a : G) :
    (Fin m→ℝ)→L[ℝ](Fin m→ℝ) :=
  oneParamAdCoordinateMapDot e (oneParamActualGroupAdDot C a)

theorem oneParamActualCoordinateAd_apply_dot {m : ℕ} (e : E ≃L[ℝ] (Fin m→ℝ))
    (a : G) (v : Fin m→ℝ) :
    oneParamActualCoordinateAdDot C e a v =
      e (oneParamActualGroupAdDot C a (e.symm v)) := rfl

theorem oneParamActualCoordinateAd_one_dot {m : ℕ} (e : E ≃L[ℝ] (Fin m→ℝ)) :
    oneParamActualCoordinateAdDot C e (1:G) = ContinuousLinearMap.id ℝ (Fin m→ℝ) := by
  apply ContinuousLinearMap.ext
  intro v
  rw [oneParamActualCoordinateAd_apply_dot,oneParamActualGroupAd_one_dot]
  exact e.apply_symm_apply v

/-- The actual group line adjoint derivative in its fixed ambient
coordinate space. The bilinear operator is the true adjoint
differential of the same analytic chart, not an imposed bracket. -/
theorem oneParamActualCoordinateAd_line_derivative_dot {m : ℕ}
    (e : E ≃L[ℝ] (Fin m→ℝ)) (g : ℝ→ℝ→G) (p t : ℝ)
    (ha : DifferentiableAt ℝ (oneParamActualGroupConjugationDot C (g p t)) 0)
    (hc : ContinuousAt (g p) t)
    (hInc : AnalyticAt ℝ (oneParamLineIncrementDot C g) ((p,t),0)) :
    HasDerivAt (fun s : ℝ=>oneParamActualCoordinateAdDot C e (g p s))
      ((oneParamActualCoordinateAdDot C e (g p t)).comp
        (oneParamActualChartCoordinateBracketDot C e
          (oneParamLineBodyCoordinateDot C g e.toContinuousLinearMap t p))) t := by
  let Q := oneParamAdCoordinateMapDot e
  let w := oneParamLineBodyDot C g t p
  let A := oneParamActualGroupAdDot C (g p t)
  have hd := oneParamActualGroupAd_line_body_derivative_dot C g p t ha hc hInc
  have hD := Q.hasFDerivAt.comp_hasDerivAt t hd
  have he : Q (A.comp (oneParamActualChartBracketDot C w)) =
      (oneParamActualCoordinateAdDot C e (g p t)).comp
        (oneParamActualChartCoordinateBracketDot C e (e w)) := by
    apply ContinuousLinearMap.ext
    intro v
    change e (A (oneParamActualChartBracketDot C w (e.symm v))) =
      oneParamActualCoordinateAdDot C e (g p t)
        (oneParamActualChartCoordinateBracketDot C e (e w) v)
    simp only [oneParamActualChartCoordinateBracket_apply_dot,oneParamActualCoordinateAd_apply_dot,
      e.symm_apply_apply,A]
  have hD' : HasDerivAt (fun s=>oneParamActualCoordinateAdDot C e (g p s))
      (Q (A.comp (oneParamActualChartBracketDot C w))) t := hD
  rw [he] at hD'
  exact hD'

/-- Ordinary scale change in the actual adjoint derivative.
The derivative of the physical time δ*t contributes exactly
one factor δ to the actual logarithmic body. -/
theorem oneParamActualCoordinateAd_scaled_line_derivative_dot {m : ℕ}
    (e : E ≃L[ℝ] (Fin m→ℝ)) (g : ℝ→ℝ→G) (p δ t : ℝ)
    (ha : DifferentiableAt ℝ (oneParamActualGroupConjugationDot C (g p (δ*t))) 0)
    (hc : ContinuousAt (g p) (δ*t))
    (hInc : AnalyticAt ℝ (oneParamLineIncrementDot C g) ((p,δ*t),0)) :
    HasDerivAt (fun s : ℝ=>oneParamActualCoordinateAdDot C e (g p (δ*s)))
      ((oneParamActualCoordinateAdDot C e (g p (δ*t))).comp
        (oneParamActualChartCoordinateBracketDot C e
          (δ • oneParamLineBodyCoordinateDot C g e.toContinuousLinearMap (δ*t) p))) t := by
  let A := oneParamActualCoordinateAdDot C e (g p (δ*t))
  let B := oneParamActualChartCoordinateBracketDot C e
  let w := oneParamLineBodyCoordinateDot C g e.toContinuousLinearMap (δ*t) p
  have hd := oneParamActualCoordinateAd_line_derivative_dot C e g p (δ*t) ha hc hInc
  have hScale : HasDerivAt (fun s : ℝ=>δ*s) δ t := by
    simpa only [id,mul_one] using (hasDerivAt_id t).const_mul δ
  have hD := hd.scomp t hScale
  have he : δ • (A.comp (B w)) = A.comp (B (δ • w)) := by
    rw [map_smul]
    apply ContinuousLinearMap.ext
    intro v
    change δ • A (B w v) = A (δ • B w v)
    exact (map_smul A δ _).symm
  have hD' : HasDerivAt (fun s=>oneParamActualCoordinateAdDot C e (g p (δ*s)))
      (δ • (A.comp (B w))) t := hD
  rw [he] at hD'
  exact hD'

end Coordinates

section ActualCollar
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E) (g : ℝ→ℝ→G)

/-- All local regularity used by the true physical adjoint equation
holds on a *single* time collar of the actual compact parameter
family. In particular both the group value and its inverse lie in
the true chart source; the increment is actually jointly analytic
and conjugation is actually differentiable at identity. -/
theorem oneParamActualLine_adjoint_regularity_collar_dot
    (K : Set ℝ) (hK : IsCompact K) (hg : PaperAnalyticGroupFamilyDot C K g) :
    ∃ R : ℝ, 0<R ∧ ∀ u∈K, ∀ t : ℝ, |t|≤R →
      g u t∈C.chart.source ∧ (g u t)⁻¹∈C.chart.source ∧
      AnalyticAt ℝ (fun z : ℝ×ℝ=>C.chart (g z.1 z.2)) (u,t) ∧
      DifferentiableAt ℝ (oneParamActualGroupConjugationDot C (g u t)) 0 ∧
      DifferentiableAt ℝ (oneParamActualGroupConjugationDot C ((g u t)⁻¹)) 0 ∧
      AnalyticAt ℝ (oneParamLineIncrementDot C g) ((u,t),0) := by
  let P (z : ℝ×ℝ) : Prop :=
    g z.1 z.2∈C.chart.source ∧ (g z.1 z.2)⁻¹∈C.chart.source ∧
    AnalyticAt ℝ (fun w : ℝ×ℝ=>C.chart (g w.1 w.2)) z ∧
    DifferentiableAt ℝ (oneParamActualGroupConjugationDot C (g z.1 z.2)) 0 ∧
    DifferentiableAt ℝ (oneParamActualGroupConjugationDot C ((g z.1 z.2)⁻¹)) 0 ∧
    AnalyticAt ℝ (oneParamLineIncrementDot C g) (z,0)
  apply Flandrin.Graph.compact_tube (p:=P) hK
  intro u hu
  have hG := oneParamLine_group_tendsto_dot C g u (hg.identity u hu)
    (hg.analytic u hu) (hg.chartLocal u hu)
  have hGi : Tendsto (fun z : ℝ×ℝ=>(g z.1 z.2)⁻¹) (𝓝 (u,0)) (𝓝 (1:G)) := by
    simpa only [inv_one] using hG.inv
  have hInvSource : ∀ᶠ z in 𝓝 (u,(0:ℝ)),(g z.1 z.2)⁻¹∈C.chart.source :=
    hGi.eventually (C.chart.open_source.mem_nhds C.one_mem)
  have hChartT : Tendsto C.chart (𝓝 (1:G)) (𝓝 (0:E)) := by
    simpa only [C.chart_one] using (C.chart.continuousAt C.one_mem).tendsto
  have hCoord : Tendsto (fun z : ℝ×ℝ=>C.chart (g z.1 z.2)) (𝓝 (u,0)) (𝓝 (0:E)) :=
    hChartT.comp hG
  have hCoordInv : Tendsto (fun z : ℝ×ℝ=>C.chart ((g z.1 z.2)⁻¹)) (𝓝 (u,0)) (𝓝 (0:E)) :=
    hChartT.comp hGi
  have hConj := oneParamActualGroupConjugation_near_chart_differentiable_dot C
  have hInc := oneParamLine_increment_analytic_dot C g u (hg.identity u hu)
    (hg.analytic u hu) (hg.chartLocal u hu)
  have hInl : Tendsto (fun z : ℝ×ℝ=>(z,(0:ℝ))) (𝓝 (u,0)) (𝓝 ((u,0),0)) :=
    (ContinuousLinearMap.inl ℝ (ℝ×ℝ) ℝ).continuous.continuousAt.tendsto
  filter_upwards [hg.chartLocal u hu,hInvSource,(hg.analytic u hu).eventually_analyticAt,
    hCoord.eventually hConj,hCoordInv.eventually hConj,
    hInl.eventually hInc.eventually_analyticAt] with z hz hzi hzA hzD hziD hzInc
  change DifferentiableAt ℝ
    (oneParamActualGroupConjugationDot C (C.chart.symm (C.chart (g z.1 z.2)))) 0 at hzD
  change DifferentiableAt ℝ
    (oneParamActualGroupConjugationDot C (C.chart.symm (C.chart ((g z.1 z.2)⁻¹)))) 0 at hziD
  rw [C.chart.left_inv hz] at hzD
  rw [C.chart.left_inv hzi] at hziD
  exact ⟨hz,hzi,hzA,hzD,hziD,hzInc⟩

/-- On the common true chart collar, the scaled physical adjoint
satisfies the exact normalized line-body ODE at every retained
parameter and scale. No differentiability of the group operation is
assumed outside the actual chart neighborhoods. -/
theorem oneParamActualLine_adjoint_ODE_on_collar_dot {m : ℕ}
    (e : E ≃L[ℝ] (Fin m→ℝ)) (K : Set ℝ) (hK : IsCompact K)
    (hg : PaperAnalyticGroupFamilyDot C K g) :
    ∃ R : ℝ,0<R ∧ ∀ u∈K,∀ δ∈Icc (0:ℝ) 1,
      (oneParamActualCoordinateAdDot C e (g u (δ*0)) =
        ContinuousLinearMap.id ℝ (Fin m→ℝ)) ∧
      ∀ t : ℝ,|t|≤R →
        HasDerivAt (fun s : ℝ=>oneParamActualCoordinateAdDot C e (g u (δ*s)))
          ((oneParamActualCoordinateAdDot C e (g u (δ*t))).comp
            (oneParamActualChartCoordinateBracketDot C e
              (δ • oneParamLineBodyCoordinateDot C g e.toContinuousLinearMap (δ*t) u))) t := by
  obtain ⟨R,hR,hReg⟩ := oneParamActualLine_adjoint_regularity_collar_dot C g K hK hg
  refine ⟨R,hR,?_⟩
  intro u hu δ hδ
  refine ⟨?_,?_⟩
  · rw [mul_zero,hg.identity u hu,oneParamActualCoordinateAd_one_dot]
  · intro t ht
    have hδt : |δ*t|≤R := by
      rw [abs_mul,abs_of_nonneg hδ.1]
      exact (mul_le_of_le_one_left (abs_nonneg t) hδ.2).trans ht
    have h := hReg u hu (δ*t) hδt
    exact oneParamActualCoordinateAd_scaled_line_derivative_dot C e g u δ t
      h.2.2.2.1 (hg.continuous u hu).continuousAt h.2.2.2.2.2

/-- Actual compact one-real-parameter analytic line adjoints admit
pointwise maximal-volume frames with a common normalized operator
ODE interval, bounded normalized body jets, true normalized brackets,
and exact physical adjoint reconstruction on that interval. The
parameter and scale are fixed before differentiating; actual ranks can
vary without any uniform inverse condition. The selected word/body
chart is retained throughout.

The compact frame receiver in source22 hides the chosen chart's
proximity witness in its conclusion. Here we retain that witness
directly from the same compact cover and invoke its exact local
frame bounds. This is necessary for the true normalized operator
field, whose analytic domain is the actual selected chart. -/
theorem oneParamActualLine_uniform_frame_adjoint_dot
    (K : Set ℝ) (hK : IsCompact K) (hg : PaperAnalyticGroupFamilyDot C K g) :
    let e := oneParamActualChartCoordinateEquivDot E
    ∃ (A : OneParamWordBodyChartCompactCoverDot
        (oneParamLineBodyCoordinateDot C g e.toContinuousLinearMap)
        (oneParamActualChartCoordinateBracketDot C e) K)
      (J : ℕ→ℝ) (T ε : ℝ), 0<T ∧ T≤A.radius ∧ 0<ε ∧ ε≤T ∧ (∀ n,0≤J n) ∧
      ∀ u∈K,∃ p∈A.selected, |u-p.1|≤(A.chart p).radius ∧
        ∀ δ∈Icc (0:ℝ) 1,∃ F : oneParamWordPointFrameDot (A.chart p) δ u,
          (∀ i j : Fin (oneParamWordPointRankDot (A.chart p) δ u),
            ‖oneParamNormalizedBracketInFrameDot (A.chart p) δ u F i j‖≤J 0) ∧
          (∀ n : ℕ,∀ t : ℝ,|t|≤T →
            ‖iteratedFDeriv ℝ n (oneParamNormalizedBodyInFrameDot (A.chart p) δ u F) t‖≤J n) ∧
          ∃ R : ℝ→(Fin (oneParamWordPointRankDot (A.chart p) δ u)→ℝ) →L[ℝ]
              (Fin (oneParamWordPointRankDot (A.chart p) δ u)→ℝ),
            R 0=ContinuousLinearMap.id ℝ _ ∧
            ∀ t∈Ioo (-ε) ε,
              ‖R t-ContinuousLinearMap.id ℝ (Fin (oneParamWordPointRankDot (A.chart p) δ u)→ℝ)‖≤1 ∧
              HasDerivAt R ((R t).comp (oneParamNormalizedFrameAdFieldDot (A.chart p) δ u F t)) t ∧
              (oneParamActualCoordinateAdDot C e (g u (δ*t))).comp
                (oneParamNormalizedFrameReconstructDot (A.chart p) δ u F) =
                (oneParamNormalizedFrameReconstructDot (A.chart p) δ u F).comp (R t) := by
  classical
  let e := oneParamActualChartCoordinateEquivDot E
  let m := Module.finrank ℝ E
  obtain ⟨A⟩ := oneParamLine_intrinsic_compact_word_body_cover_dot C g K hK hg
  obtain ⟨R₀,hR₀,hActual⟩ := oneParamActualLine_adjoint_ODE_on_collar_dot C g e K hK hg
  let T := min A.radius R₀
  have hT : 0<T := lt_min A.radius_pos hR₀
  have hTA : T≤A.radius := min_le_left _ _
  have hTR : T≤R₀ := min_le_right _ _
  let N := ∑ p ∈ A.selected,(Fintype.card (A.chart p).table.indices:ℝ)
  let M (n : ℕ) := (A.jets n).choose
  let J (n : ℕ) := N*M n
  have hM (n : ℕ) := (A.jets n).choose_spec
  have hN : 0≤N := Finset.sum_nonneg (fun _ _=>Nat.cast_nonneg _)
  have hJ (n : ℕ) : 0≤J n := mul_nonneg hN (hM n).1
  let L := (m:ℝ)^2*(J 0)^2
  let ε := oneParamOperatorODETimeDot T L
  have hε : 0<ε ∧ ε≤T := oneParamOperatorODETime_pos_dot hT (by positivity)
  refine ⟨A,J,T,ε,hT,hTA,hε.1,hε.2,hJ,?_⟩
  intro u hu
  obtain ⟨p,hp,_,hNear⟩ := A.cover u hu
  let D := A.chart p
  have hParam : |u-p.1|≤D.radius :=
    hNear u (by simpa only [sub_self,abs_zero] using A.radius_pos.le)
  have hHalf : D.radius/2≤D.radius := div_le_self D.radius_pos.le one_le_two
  have hr : T≤D.radius := hTA.trans ((A.radius_half p hp).trans hHalf)
  have hBall : u ∈ Metric.closedBall p.1 D.table.radius := by
    rw [Metric.mem_closedBall,Real.dist_eq]
    exact hParam.trans D.radius_table
  have hCard : (Fintype.card D.table.indices:ℝ)≤N :=
    Finset.single_le_sum (fun q _=>Nat.cast_nonneg (Fintype.card (A.chart q).table.indices)) hp
  refine ⟨p,hp,hParam,?_⟩
  intro δ hδ
  obtain ⟨F⟩ := oneParamWordBodyChart_pointwise_frame_dot D δ u
  have hBracket (i j : Fin (oneParamWordPointRankDot D δ u)) :
      ‖oneParamNormalizedBracketInFrameDot D δ u F i j‖≤J 0 := by
    have hCoeff (k : D.table.indices) :
        ‖oneParamBracketScaledCoeffDot D.table δ (F.pick i) (F.pick j) k u‖≤M 0 := by
      have H := ((hM 0).2 p hp).2 δ hδ (F.pick i) (F.pick j) k u hBall
      rw [norm_iteratedFDeriv_zero] at H
      exact H
    exact (oneParamNormalizedBracketInFrame_norm_le_dot D δ u F i j (hM 0).1 hCoeff).trans
      (mul_le_mul_of_nonneg_right hCard (hM 0).1)
  have hJet (n : ℕ) (t : ℝ) (ht : |t|≤T) :
      ‖iteratedFDeriv ℝ n (oneParamNormalizedBodyInFrameDot D δ u F) t‖≤J n := by
    have hm : (δ,(t,u-p.1)) ∈ Icc (0:ℝ) 1 ×ˢ Metric.closedBall (0:ℝ×ℝ) D.radius := by
      refine ⟨hδ,?_⟩
      rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
      exact max_le (ht.trans hr) hParam
    have hCoeff (k : D.table.indices) :
        ‖iteratedFDeriv ℝ n (fun z : ℝ×(ℝ×ℝ) => D.coeff k z.1 z.2.1 z.2.2)
          (δ,(t,u-p.1))‖≤M n :=
      ((hM n).2 p hp).1 k _ hm
    exact (oneParamNormalizedBodyInFrame_jet_le_dot D δ u F n hδ (ht.trans hr) hParam hCoeff).trans
      (mul_le_mul_of_nonneg_right hCard (hM n).1)
  refine ⟨F,hBracket,hJet,?_⟩
  let Z := fun t=>oneParamActualCoordinateAdDot C e (g u (δ*t))
  have hZero : Z 0=ContinuousLinearMap.id ℝ _ := (hActual u hu δ hδ).1
  have hBody (t : ℝ) (ht : t∈Icc (-T) T) :
      ‖oneParamNormalizedBodyInFrameDot D δ u F t‖≤J 0 := by
    simpa only [norm_iteratedFDeriv_zero] using hJet 0 t (abs_le.mpr ht)
  have hPhys (t : ℝ) (ht : t∈Ioo (-T) T) :
      HasDerivAt Z ((Z t).comp
        (oneParamActualChartCoordinateBracketDot C e
          (δ • oneParamLineBodyCoordinateDot C g e.toContinuousLinearMap (δ*t) u))) t :=
    (hActual u hu δ hδ).2 t ((abs_lt.mpr ht).le.trans hTR)
  exact oneParamNormalizedFrameAd_reconstruct_ODE_dot D δ u F Z T (J 0)
    hT hr (hJ 0) hδ hParam hBody hBracket hZero hPhys


end ActualCollar

#check oneParamAdCoordinateMapDot
#print axioms oneParamAdCoordinateMapDot
#check oneParamActualCoordinateAdDot
#print axioms oneParamActualCoordinateAdDot
#check oneParamActualCoordinateAd_apply_dot
#print axioms oneParamActualCoordinateAd_apply_dot
#check oneParamActualCoordinateAd_one_dot
#print axioms oneParamActualCoordinateAd_one_dot
#check oneParamActualCoordinateAd_line_derivative_dot
#print axioms oneParamActualCoordinateAd_line_derivative_dot
#check oneParamActualCoordinateAd_scaled_line_derivative_dot
#print axioms oneParamActualCoordinateAd_scaled_line_derivative_dot
#check oneParamActualLine_adjoint_regularity_collar_dot
#print axioms oneParamActualLine_adjoint_regularity_collar_dot
#check oneParamActualLine_adjoint_ODE_on_collar_dot
#print axioms oneParamActualLine_adjoint_ODE_on_collar_dot

#check oneParamActualLine_uniform_frame_adjoint_dot
#print axioms oneParamActualLine_uniform_frame_adjoint_dot

end Wigner.Supplement51.Parametric
