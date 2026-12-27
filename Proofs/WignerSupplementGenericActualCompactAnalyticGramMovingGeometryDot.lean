module
public import WignerSupplementOneParameterActualIndexedCompactGramChoiceDot
public import WignerSupplementOneParameterActualIndexedFrozenHeldFrameConstructionDot
public import WignerSupplementOneParameterActualCompactLiteralMovingGeometryDot
public import WignerSupplementOneParameterActualLiteralReserveGeometryDot

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set Metric Matrix Wigner.SupplementPV Wigner.SupplementPV.AnalyticWordControlDot
open scoped Topology Matrix BigOperators

section Actual
variable {G E X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [LocallyCompactSpace G] [T2Space G]
  (C : PaperLocalAnalyticGroupChartDot G E) (g : X→ℝ→G)

omit [FiniteDimensional ℝ X] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [LocallyCompactSpace G] [T2Space G] in
/-- Pull back the TRUE original analytic reserve motion and
inner-word endpoint/insertion chart collar to one fixed original
parameter. This preserves all actual group expressions and
physical times, not a new per-parameter existential radius. -/
theorem oneParamIndexedFrozen_reserve_pair_pullback_dot {L N : ℕ}
    (u : X) (p : ℝ) (y : OneParamReservePhysicalLeafTimesDot L N)
    (b : Bool) (bB : Fin L→Bool) (bW : Fin N→Bool)
    (h : OneParamActualEndpointPairAtDot C (oneParamReserveMotionWordExprDot g b bB)
      (oneParamReserveInnerWordExprDot g bW) (u,y)) :
    OneParamActualEndpointPairAtDot C
      (oneParamReserveMotionWordExprDot (oneParamFreezeActualFamilyDot g u) b bB)
      (oneParamReserveInnerWordExprDot (oneParamFreezeActualFamilyDot g u) bW) (p,y) := by
  let f : (ℝ×OneParamReservePhysicalLeafTimesDot L N)→(X×OneParamReservePhysicalLeafTimesDot L N) :=
    fun z=>(u,z.2)
  have hf : AnalyticAt ℝ f (p,y) := analyticAt_const.prod
    ((ContinuousLinearMap.snd ℝ ℝ (OneParamReservePhysicalLeafTimesDot L N)).analyticAt (p,y))
  exact oneParamActualEndpointPairAt_comp_dot C (f:=f) (y:=(p,y)) h hf

/-- The actual matrix-free compact family of reserve geometry
for an arbitrary finite-dimensional compact parameter analytic group curve. All constants,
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
theorem oneParamGenericActualLine_literalReserve_compactGeometry_dot
    (K : Set X) (hK : IsCompact K) (hg : PaperAnalyticGroupFamilyDot C K g) :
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
  obtain ⟨tags,P,⟨Q⟩⟩ := oneParamActualIndexedFrozenHeldFamily_exists_dot C e g K hK hg
  let N := P.meshDegree
  let n := oneParamIntrinsicCommonReserveCountDot m N
  obtain ⟨τ,R,C₀,K₀,h,c,hτ,hτ1,hτr,hτR,hC₀,hK₀,_,hh,_,_,_,hc,hCollar,hCompact,hActual⟩ :=
    oneParamActualIndexedHeldFamily_compactGram_choice_dot C e g K hK hg P Q
  let V₀ := 48*τ*P.J 0
  have hV₀ : 0≤V₀ := mul_nonneg (mul_nonneg (by norm_num) hτ.le) (P.jet_nonnegative 0)
  refine ⟨N,τ,C₀,K₀,h,c,V₀,oneParamIntrinsicCommonReserveCount_pos_dot m N,
    hτ,by linarith,hV₀,hC₀,hK₀,hh,hc,hCompact,?_⟩
  intro u hu δ hδ ρ hρ flip z hz t ht
  let u₀ : K := ⟨u,hu⟩
  obtain ⟨F,⟨D⟩⟩ := P.held u₀ δ hδ
  have hRank := hActual u₀ δ hδ F D
  let d := oneParamWordPointRankDot (P.chart u₀) δ 0
  let U := fun q=>Ring.inverse (D.R q)
  let v := oneParamNormalizedBodyInFrameDot (P.chart u₀) δ 0 F
  let b := oneParamIntrinsicReserveSignsDot n flip
  let a := oneParamIntrinsicReserveRatioDot n ρ
  let θ := oneParamCanonicalAtomCoefficientArrayDot D.R U v b a
  let rates := oneParamIntrinsicReserveRatesDot n τ ρ
  let Wmat := oneParamCanonicalNormalizedRightMatrixDot D.R U v b rates
  let Wcoeff := oneParamCanonicalCoefficientWordMatrixDot τ θ
  have hd : d≤m := oneParamFiniteSpanRank_le_fin_dot
    (oneParamWordBodyChartScaledColumnDot (P.chart u₀) δ 0)
  obtain ⟨_,_,_,hθ,hMatrix⟩ := hRank ρ hρ flip
  let gf := oneParamFreezeActualFamilyDot g u
  have hCollar' : ∀ p∈(Set.univ : Set ℝ),∀ y : OneParamReservePhysicalLeafTimesDot 3 (n*4),‖y‖≤R→
      ∀ (b : Bool) (bB : Fin 3→Bool) (bW : Fin (n*4)→Bool),
      OneParamActualEndpointPairAtDot C (oneParamReserveMotionWordExprDot gf b bB)
        (oneParamReserveInnerWordExprDot gf bW) (p,y) := by
    intro p _ y hy b bB bW
    exact oneParamIndexedFrozen_reserve_pair_pullback_dot C g u p y b bB bW
      (hCollar u hu y hy b bB bW)
  obtain ⟨H⟩ := oneParamHeldFrame_actual_literalReserve_geometry_dot C e gf (P.chart u₀) δ 0 F P.J P.T P.r D
    (Set.mem_univ _) hCollar' τ ρ hτ hτ1 hτr hτR P.jet_nonnegative hρ flip z hz t ht
  have hEq : ∀ x∈closedBall (0:Fin (n*4)→ℝ) 3,Wcoeff x=Wmat x := by
    intro x hx
    apply hMatrix
    exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt (by norm_num))
  exact ⟨d,hd,θ,hθ,⟨OneParamActualLiteralReserveRealizationDot.replaceMatrix C H hEq⟩⟩

end Actual

#check oneParamIndexedFrozen_reserve_pair_pullback_dot
#print axioms oneParamIndexedFrozen_reserve_pair_pullback_dot
#check oneParamGenericActualLine_literalReserve_compactGeometry_dot
#print axioms oneParamGenericActualLine_literalReserve_compactGeometry_dot

end Wigner.Supplement51.Parametric
