module
public import WignerSupplementOneParameterActualLiteralReserveGeometryDot

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set Metric Matrix Wigner.SupplementPV Wigner.SupplementPV.AnalyticWordControlDot
open scoped Topology Matrix BigOperators

section Actual
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E) (g : ℝ→ℝ→G)

/-- The actual matrix-free compact family of reserve geometry
for a one-real-parameter analytic group curve. All constants,
the dyadic positive word length, sampled mesh, physical clock,
and compact analytic coefficient/rank families are fixed before
every physical parameter, coarse scale, fine/coarse ratio,
flip and outside reserve argument.

For every actual phase choice, the true signed reserve motion
and true inner word have one shared insertion differential. Its
physical columns coincide with the SAME coefficient matrix
from the compact family on the actual radius-three cube, and
its velocity is at most V₀ times the actual fine/coarse ratio.
The compact Gram for each numerical rank and flip is genuinely
joint directionally analytic and nonzero on its open cube in
each parameter fiber, even at coefficient-array limit points.
No uniform ambient inverse, additional rank input, faithful
matrix representation, or moving-frame derivative is assumed. -/
theorem oneParamActualLine_literalReserve_compactGeometry_dot
    (K : Set ℝ) (hK : IsCompact K) (hg : PaperAnalyticGroupFamilyDot C K g) :
    ∃ (N : ℕ) (τ C₀ K₀ h c V₀ : ℝ),
      let m := Module.finrank ℝ E
      let n := oneParamIntrinsicCommonReserveCountDot m N
      0<n ∧ 0<τ ∧ τ≤1 ∧ 0≤V₀ ∧ 0≤C₀ ∧ 1≤K₀ ∧ 0<h ∧ 0<c ∧
      (∀ d≤m,∀ flip : Bool,
        let P := oneParamIntrinsicCanonicalCompactParamDot d N n h τ C₀ K₀ c flip
        let U := ball (0:Fin (n*4)→ℝ) 4
        IsCompact P ∧
          (∀ i j,PaperJointDirectionalAnalyticDot
            (fun θ x=>oneParamCanonicalCoefficientWordMatrixDot τ θ x i j) P U) ∧
          PaperJointDirectionalAnalyticDot (oneParamCanonicalCoefficientGramDot τ) P U ∧
          ∀ θ∈P,∃ x∈U,oneParamCanonicalCoefficientGramDot τ θ x≠0) ∧
      ∀ u∈K,∀ δ∈Icc (0:ℝ) 1,∀ ρ∈Icc (0:ℝ) 1,∀ flip : Bool,
        ∀ (z : Fin 3→ℝ),‖z‖≤3→∀ t : ℝ,|t|≤3→
        ∃ d≤m,∃ θ∈oneParamIntrinsicCanonicalCompactParamDot d N n h τ C₀ K₀ c flip,
        let h₀ := fun q : ℝ=>g u (δ*q)
        let W := oneParamActualLiteralInnerWordDot h₀ n τ ρ flip
        let M := oneParamActualLiteralReserveMotionDot h₀ τ ρ flip z t
        let Wcoeff := oneParamCanonicalCoefficientWordMatrixDot τ θ
        Nonempty (OneParamActualLiteralReserveRealizationDot C M W Wcoeff (V₀*ρ)) := by
  let e := oneParamActualChartCoordinateEquivDot E
  let m := Module.finrank ℝ E
  obtain ⟨A,J,T,r,_,_,hr,_,hJ,hFrame⟩ :=
    oneParamActualLine_compact_held_frame_word_data_dot C g K hK hg
  let N := A.selected.sup (fun p=>(A.chart p).table.indices.sup oneParamBracketWordDegreeDot)
  let n := oneParamIntrinsicCommonReserveCountDot m N
  obtain ⟨τ,R,C₀,K₀,h,c,hτ,hτ1,hτr,hτR,hC₀,hK₀,_,hh,_,_,_,hc,hCollar,hCompact,hActual⟩ :=
    oneParamActualHeldFamily_compactGram_choice_dot C e g K hK hg A J T r hr hJ hFrame
  let V₀ := 48*τ*J 0
  have hV₀ : 0≤V₀ := mul_nonneg (mul_nonneg (by norm_num) hτ.le) (hJ 0)
  refine ⟨N,τ,C₀,K₀,h,c,V₀,oneParamIntrinsicCommonReserveCount_pos_dot m N,
    hτ,by linarith,hV₀,hC₀,hK₀,hh,hc,hCompact,?_⟩
  intro u hu δ hδ ρ hρ flip z hz t ht
  obtain ⟨p,_,hP⟩ := hActual u hu
  obtain ⟨F,D,hRank⟩ := hP δ hδ
  let d := oneParamWordPointRankDot (A.chart p) δ u
  let U := fun q=>Ring.inverse (D.R q)
  let v := oneParamNormalizedBodyInFrameDot (A.chart p) δ u F
  let b := oneParamIntrinsicReserveSignsDot n flip
  let a := oneParamIntrinsicReserveRatioDot n ρ
  let θ := oneParamCanonicalAtomCoefficientArrayDot D.R U v b a
  let rates := oneParamIntrinsicReserveRatesDot n τ ρ
  let Wmat := oneParamCanonicalNormalizedRightMatrixDot D.R U v b rates
  let Wcoeff := oneParamCanonicalCoefficientWordMatrixDot τ θ
  have hd : d≤m := oneParamFiniteSpanRank_le_fin_dot
    (oneParamWordBodyChartScaledColumnDot (A.chart p) δ u)
  obtain ⟨_,_,_,hθ,hMatrix⟩ := hRank ρ hρ flip
  obtain ⟨H⟩ := oneParamHeldFrame_actual_literalReserve_geometry_dot C e g (A.chart p) δ u F J T r D
    hu hCollar τ ρ hτ hτ1 hτr hτR hJ hρ flip z hz t ht
  have hEq : ∀ x∈closedBall (0:Fin (n*4)→ℝ) 3,Wcoeff x=Wmat x := by
    intro x hx
    apply hMatrix
    exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt (by norm_num))
  exact ⟨d,hd,θ,hθ,⟨OneParamActualLiteralReserveRealizationDot.replaceMatrix C H hEq⟩⟩

end Actual

#check oneParamActualLine_literalReserve_compactGeometry_dot
#print axioms oneParamActualLine_literalReserve_compactGeometry_dot

end Wigner.Supplement51.Parametric
