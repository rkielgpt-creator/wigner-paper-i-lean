module
public import WignerSupplementActualIntrinsicGeneratedFiniteFramesDot
public import WignerSupplementActualPureLeftBodiesDot

@[expose] public section

/-! The actual one-curve ordinary left logarithmic coefficients
have their shifted pure bidegrees in the SAME genuine generated
subalgebra as the actual intrinsic symmetric radial data. The
half Y is recovered from the actual Y² pure axis, not introduced
as an unrelated generator. Coefficient actions of the true
inverse adjoints preserve that actual generated subspace, and
true analytic sums preserve it on a common neighborhood. The
true forward adjoints preserve it by finite-dimensional
restriction plus the actual inverse identity. -/
noncomputable section
namespace Wigner.Supplement51.Parametric
open Wigner.SupplementPV Wigner.SupplementPV.AnalyticWordControlDot WignerPaperISteinStreet
open Set Filter
open scoped Topology ContDiff

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E)

theorem intrinsicAnalyticCurve_square_dot (Y : ℝ→G) (hY : PaperAnalyticGroupCurveDot C Y) :
    PaperAnalyticGroupCurveDot C (fun t=>Y t*Y t) := by
  have hExpr : OneParamChartAnalyticExprDot C Y (0:ℝ) :=
    ⟨hY.identity,hY.continuous.continuousAt,hY.analytic⟩
  exact ⟨by simp [hY.identity],hY.continuous.mul hY.continuous,
    (oneParamChartExpr_mul_dot C hExpr hExpr).analytic⟩

/-- The actual ordinary body and radial body coefficient shift
is exactly one degree. The actual chart derivative definition
is equal to the radial field on a genuine local germ. -/
theorem intrinsicActualCurveRadial_leftCoeff_dot (X : ℝ→G)
    (hX : PaperAnalyticGroupCurveDot C X) (n : ℕ) :
    ordinaryTaylorCoeffDot (intrinsicActualCurveRadialIncrementBodyDot C X) (n+1)=
      ordinaryTaylorCoeffDot (intrinsicCurveLeftBodyDot C X) n := by
  rw [ordinaryTaylorCoeff_congr_dot (intrinsicActualCurveRadialIncrementBody_near_eq_dot C X hX)]
  exact ordinaryTaylorCoeff_t_smul_succ_dot (intrinsicCurveLeftBodyDot C X) n
    (intrinsicCurve_leftBody_analytic_dot C X hX).contDiffAt

/-- Exact grades of the actual X and Y² radial coefficients
have first and second pure degrees respectively. The half Y
first-order coefficients have the same second-axis grades via
the prior actual symmetric recurrence. -/
theorem intrinsicActualPureRadialBodies_grade_dot (X Y : ℝ→G)
    (hX : PaperAnalyticGroupCurveDot C X) (hY : PaperAnalyticGroupCurveDot C Y) (n : ℕ) :
    let W := ordinaryBivariateTaylorCoeffDot (intrinsicActualSymmetricRadialBodyDot C X Y)
    let Grade := pureBracketGradeDot (forgetContinuousBracketDot (oneParamActualChartBracketDot C))
      (fun k=>W k 0) (fun k=>W 0 k)
    ordinaryTaylorCoeffDot (intrinsicCurveRadialBodyDot C X) n∈Grade (n,0) ∧
    ordinaryTaylorCoeffDot (intrinsicCurveRadialBodyDot C Y) n∈Grade (0,n) ∧
    ordinaryTaylorCoeffDot (intrinsicCurveRadialBodyDot C (fun t=>Y t*Y t)) n∈Grade (0,n) := by
  let B := forgetContinuousBracketDot (oneParamActualChartBracketDot C)
  let W := ordinaryBivariateTaylorCoeffDot (intrinsicActualSymmetricRadialBodyDot C X Y)
  let Grade := pureBracketGradeDot B (fun k=>W k 0) (fun k=>W 0 k)
  have hYY := intrinsicAnalyticCurve_square_dot C Y hY
  have hxe : ordinaryTaylorCoeffDot (intrinsicCurveRadialBodyDot C X) n=W n 0 := by
    rw [←ordinaryTaylorCoeff_congr_dot (intrinsicActualCurveRadialIncrementBody_near_eq_dot C X hX) n]
    exact (intrinsicActualSymmetricRadialBody_pure_coeffs_dot C X Y hX hY n).1.symm
  have hye : ordinaryTaylorCoeffDot (intrinsicCurveRadialBodyDot C (fun t=>Y t*Y t)) n=W 0 n := by
    rw [←ordinaryTaylorCoeff_congr_dot (intrinsicActualCurveRadialIncrementBody_near_eq_dot C _ hYY) n]
    exact (intrinsicActualSymmetricRadialBody_pure_coeffs_dot C X Y hX hY n).2.symm
  have hHalf : ordinaryTaylorCoeffDot (intrinsicCurveRadialBodyDot C Y) n∈Grade (0,n) :=
    (intrinsicActualSymmetricRadialBody_half_second_grade_dot C X Y hX hY n).1
  refine ⟨?_,hHalf,?_⟩
  · by_cases hn : n=0
    · subst n
      rw [ordinaryTaylorCoeff_zero_dot,intrinsicCurveRadialBodyDot,zero_smul]
      exact Submodule.zero_mem _
    · rw [hxe]
      exact pureBracketGrade_first_dot B (fun k=>W k 0) (fun k=>W 0 k) n (Nat.pos_of_ne_zero hn)
  · by_cases hn : n=0
    · subst n
      rw [ordinaryTaylorCoeff_zero_dot,intrinsicCurveRadialBodyDot,zero_smul]
      exact Submodule.zero_mem _
    · rw [hye]
      exact pureBracketGrade_second_dot B (fun k=>W k 0) (fun k=>W 0 k) n (Nat.pos_of_ne_zero hn)

theorem intrinsicActualPureLeftBodies_grade_dot (X Y : ℝ→G)
    (hX : PaperAnalyticGroupCurveDot C X) (hY : PaperAnalyticGroupCurveDot C Y) (n : ℕ) :
    let W := ordinaryBivariateTaylorCoeffDot (intrinsicActualSymmetricRadialBodyDot C X Y)
    let Grade := pureBracketGradeDot (forgetContinuousBracketDot (oneParamActualChartBracketDot C))
      (fun k=>W k 0) (fun k=>W 0 k)
    ordinaryTaylorCoeffDot (intrinsicCurveLeftBodyDot C X) n∈Grade (n+1,0) ∧
    ordinaryTaylorCoeffDot (intrinsicCurveLeftBodyDot C Y) n∈Grade (0,n+1) ∧
    ordinaryTaylorCoeffDot (intrinsicCurveLeftBodyDot C (fun t=>Y t*Y t)) n∈Grade (0,n+1) := by
  have h := intrinsicActualPureRadialBodies_grade_dot C X Y hX hY (n+1)
  dsimp only at h ⊢
  have hxe := ordinaryTaylorCoeff_t_smul_succ_dot (intrinsicCurveLeftBodyDot C X) n
    (intrinsicCurve_leftBody_analytic_dot C X hX).contDiffAt
  have hye := ordinaryTaylorCoeff_t_smul_succ_dot (intrinsicCurveLeftBodyDot C Y) n
    (intrinsicCurve_leftBody_analytic_dot C Y hY).contDiffAt
  have hyye := ordinaryTaylorCoeff_t_smul_succ_dot (intrinsicCurveLeftBodyDot C (fun t=>Y t*Y t)) n
    (intrinsicCurve_leftBody_analytic_dot C _ (intrinsicAnalyticCurve_square_dot C Y hY)).contDiffAt
  change ordinaryTaylorCoeffDot (intrinsicCurveRadialBodyDot C X) (n+1)=_ at hxe
  change ordinaryTaylorCoeffDot (intrinsicCurveRadialBodyDot C Y) (n+1)=_ at hye
  change ordinaryTaylorCoeffDot (intrinsicCurveRadialBodyDot C (fun t=>Y t*Y t)) (n+1)=_ at hyye
  rwa [hxe,hye,hyye] at h

/-- Both true inverse adjoint coefficient actions have their
correct added pure degrees, not arbitrary matrix actions. -/
theorem intrinsicActualInverseAdjoint_coeff_grade_dot (X Y : ℝ→G)
    (hX : PaperAnalyticGroupCurveDot C X) (hY : PaperAnalyticGroupCurveDot C Y) (n i j : ℕ)
    (v : E) :
    let W := ordinaryBivariateTaylorCoeffDot (intrinsicActualSymmetricRadialBodyDot C X Y)
    let Grade := pureBracketGradeDot (forgetContinuousBracketDot (oneParamActualChartBracketDot C))
      (fun k=>W k 0) (fun k=>W 0 k)
    v∈Grade (i,j) →
      ordinaryTaylorCoeffDot (intrinsicCurveInverseAdjointDot C X) n v∈Grade (i+n,j) ∧
      ordinaryTaylorCoeffDot (intrinsicCurveInverseAdjointDot C Y) n v∈Grade (i,j+n) := by
  let B := forgetContinuousBracketDot (oneParamActualChartBracketDot C)
  let W := ordinaryBivariateTaylorCoeffDot (intrinsicActualSymmetricRadialBodyDot C X Y)
  let Grade := pureBracketGradeDot B (fun k=>W k 0) (fun k=>W 0 k)
  dsimp only
  intro hv
  have hXc := adjoint_first_grade_dot B (ordinaryTaylorCoeffDot (intrinsicCurveRadialBodyDot C X))
    (fun k=>(ordinaryTaylorCoeffDot (intrinsicCurveInverseAdjointDot C X) k).toLinearMap)
    (intrinsicCurve_formalRadialAdjoint_dot C X hX) Grade
    (fun k _=>(intrinsicActualPureRadialBodies_grade_dot C X Y hX hY k).1)
    (pureBracketGrade_bracket_dot B (fun k=>W k 0) (fun k=>W 0 k)) n i j v hv
  exact ⟨hXc,(intrinsicActualSymmetricRadialBody_half_second_grade_dot C X Y hX hY n).2 i j v hv⟩

/-- Every exact homogeneous grade is a subspace of the true
generated Lie algebra, with the already proved intrinsic Lie
instance. This uses only the literal inclusion of word sets. -/
theorem intrinsicPureGrade_le_generated_dot (U V : ℕ→E) (i j : ℕ) :
    letI : LieRing E := intrinsicChartLieRingDot C
    letI : LieAlgebra ℝ E := intrinsicChartLieAlgebraDot C
    pureBracketGradeDot (forgetContinuousBracketDot (oneParamActualChartBracketDot C)) U V (i,j)≤
      (paperGeneratedPureLieDot U V).toSubmodule := by
  let : LieRing E := intrinsicChartLieRingDot C
  let : LieAlgebra ℝ E := intrinsicChartLieAlgebraDot C
  rw [intrinsicChartBracket_forget_eq_lie_dot C]
  change Submodule.span ℝ {v | ∃ w : PureBigradedBracketWordDot,pureWordDegreeDot w=(i,j) ∧
      pureWordEvalDot paperLiePureBracketDot U V w=v}≤
    Submodule.span ℝ (Set.range (paperLiePureWordAmbientDot U V))
  apply Submodule.span_mono
  rintro _ ⟨w,_,rfl⟩
  exact ⟨w,rfl⟩

/-- An actual linear coefficient action transporting every
homogeneous grade into some homogeneous grade automatically
preserves the actual generated subspace. -/
theorem intrinsicPureGradeMap_mem_generated_dot (U V : ℕ→E) (L : E→ₗ[ℝ] E)
    (d : ℕ×ℕ→ℕ×ℕ)
    (hL : ∀ i j : ℕ,∀ v : E,
      v∈pureBracketGradeDot (forgetContinuousBracketDot (oneParamActualChartBracketDot C)) U V (i,j) →
      L v∈pureBracketGradeDot (forgetContinuousBracketDot (oneParamActualChartBracketDot C)) U V (d (i,j))) :
    letI : LieRing E := intrinsicChartLieRingDot C
    letI : LieAlgebra ℝ E := intrinsicChartLieAlgebraDot C
    ∀ v : E,v∈paperGeneratedPureLieDot U V → L v∈paperGeneratedPureLieDot U V := by
  let : LieRing E := intrinsicChartLieRingDot C
  let : LieAlgebra ℝ E := intrinsicChartLieAlgebraDot C
  let P := (paperGeneratedPureLieDot U V).toSubmodule
  have hP : P≤P.comap L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    have hw := pureBracketGrade_word_dot
      (forgetContinuousBracketDot (oneParamActualChartBracketDot C)) U V w
    rw [intrinsicChartBracket_forget_eq_lie_dot C] at hw
    have hw' : paperLiePureWordAmbientDot U V w∈
        pureBracketGradeDot (forgetContinuousBracketDot (oneParamActualChartBracketDot C)) U V
          ((pureWordDegreeDot w).1,(pureWordDegreeDot w).2) := by
      rw [intrinsicChartBracket_forget_eq_lie_dot C]
      exact hw
    have ht := hL (pureWordDegreeDot w).1 (pureWordDegreeDot w).2 _ hw'
    exact (intrinsicPureGrade_le_generated_dot C U V (d (pureWordDegreeDot w)).1
      (d (pureWordDegreeDot w)).2) ht
  intro v hv
  exact hP hv

theorem intrinsicActualInverseAdjoint_coeff_mem_generated_dot (X Y : ℝ→G)
    (hX : PaperAnalyticGroupCurveDot C X) (hY : PaperAnalyticGroupCurveDot C Y) (n : ℕ) :
    letI : LieRing E := intrinsicChartLieRingDot C
    letI : LieAlgebra ℝ E := intrinsicChartLieAlgebraDot C
    let W := ordinaryBivariateTaylorCoeffDot (intrinsicActualSymmetricRadialBodyDot C X Y)
    let P := paperGeneratedPureLieDot (fun k=>W k 0) (fun k=>W 0 k)
    ∀ v : E,v∈P →
      ordinaryTaylorCoeffDot (intrinsicCurveInverseAdjointDot C X) n v∈P ∧
      ordinaryTaylorCoeffDot (intrinsicCurveInverseAdjointDot C Y) n v∈P := by
  let : LieRing E := intrinsicChartLieRingDot C
  let : LieAlgebra ℝ E := intrinsicChartLieAlgebraDot C
  let W := ordinaryBivariateTaylorCoeffDot (intrinsicActualSymmetricRadialBodyDot C X Y)
  let U := fun k=>W k 0
  let V := fun k=>W 0 k
  dsimp only
  intro v hv
  exact ⟨intrinsicPureGradeMap_mem_generated_dot C U V
      (ordinaryTaylorCoeffDot (intrinsicCurveInverseAdjointDot C X) n).toLinearMap
      (fun p=>(p.1+n,p.2))
      (fun i j x hx=>(intrinsicActualInverseAdjoint_coeff_grade_dot C X Y hX hY n i j x hx).1) v hv,
    intrinsicPureGradeMap_mem_generated_dot C U V
      (ordinaryTaylorCoeffDot (intrinsicCurveInverseAdjointDot C Y) n).toLinearMap
      (fun p=>(p.1,p.2+n))
      (fun i j x hx=>(intrinsicActualInverseAdjoint_coeff_grade_dot C X Y hX hY n i j x hx).2) v hv⟩

/-- Actual inverse-adjoint preservation on a single genuine
neighborhood, uniform in every vector of the fixed submodule.
The radius comes from the operator-valued series, before the
vector is chosen. No ambient basis bound is assumed. -/
theorem intrinsicAnalyticCLMCurve_preserves_near_dot (A : ℝ→E→L[ℝ]E)
    (hA : AnalyticAt ℝ A 0) (P : Submodule ℝ E)
    (hcoef : ∀ n : ℕ,∀ v : E,v∈P → ordinaryTaylorCoeffDot A n v∈P) :
    ∀ᶠ t : ℝ in 𝓝 0,∀ v : E,v∈P → A t v∈P := by
  obtain ⟨p,r,hp⟩ := hA
  have hc : IsClosed (P : Set E) := P.isClosed_of_finiteDimensional
  filter_upwards [Metric.eball_mem_nhds (0:ℝ) hp.r_pos] with t ht
  intro v hv
  let L : (E→L[ℝ]E)→L[ℝ]E := ContinuousLinearMap.apply ℝ E v
  apply hc.mem_of_tendsto (L.hasSum (ordinaryTaylorCoeff_hasSum_onBall_dot A p r hp t ht))
  refine Eventually.of_forall fun s=>?_
  apply P.sum_mem
  intro n _
  change t^n • ordinaryTaylorCoeffDot A n v∈P
  exact P.smul_mem _ (hcoef n v hv)

/-- True left inverse and finite-dimensional restriction give
preservation by the forward map too. Not an ambient
surjectivity or subgroup-closure hypothesis. -/
theorem intrinsicInversePair_preserves_forward_dot (P : Submodule ℝ E)
    (A F : E→L[ℝ]E) (hFA : F*A=1)
    (hA : ∀ v : E,v∈P → A v∈P) :
    ∀ v : E,v∈P → F v∈P := by
  let T : P→ₗ[ℝ]P :=
    { toFun := fun v=>⟨A v,hA v v.property⟩
      map_add' := fun u v=>Subtype.ext (map_add A (u:E) (v:E))
      map_smul' := fun a v=>Subtype.ext (map_smul A a (v:E)) }
  have hF (v : E) : F (A v)=v := by
    have h := DFunLike.congr_fun hFA v
    change F (A v)=v at h
    exact h
  have hT : Function.Injective T := by
    intro u v he
    have h := congrArg (fun z : P=>(z:E)) he
    change A u=A v at h
    exact Subtype.ext ((hF u).symm.trans ((congrArg F h).trans (hF v)))
  have hs : Function.Surjective T := LinearMap.surjective_of_injective hT
  intro v hv
  obtain ⟨u,hu⟩ := hs ⟨v,hv⟩
  have he : A u=v := congrArg (fun z : P=>(z:E)) hu
  rw [←he,hF]
  exact u.property

/-- Actual inverse and forward adjoints of both curves
preserve the same generated proper Lie subalgebra on one
neighborhood, with all vectors chosen only afterwards. -/
theorem intrinsicActualBothAdjoints_near_preserve_generated_dot (X Y : ℝ→G)
    (hX : PaperAnalyticGroupCurveDot C X) (hY : PaperAnalyticGroupCurveDot C Y) :
    letI : LieRing E := intrinsicChartLieRingDot C
    letI : LieAlgebra ℝ E := intrinsicChartLieAlgebraDot C
    let W := ordinaryBivariateTaylorCoeffDot (intrinsicActualSymmetricRadialBodyDot C X Y)
    let P := paperGeneratedPureLieDot (fun k=>W k 0) (fun k=>W 0 k)
    ∀ᶠ t : ℝ in 𝓝 0,∀ v : E,v∈P →
      intrinsicCurveInverseAdjointDot C X t v∈P ∧
      intrinsicCurveForwardAdjointDot C X t v∈P ∧
      intrinsicCurveInverseAdjointDot C Y t v∈P ∧
      intrinsicCurveForwardAdjointDot C Y t v∈P := by
  let : LieRing E := intrinsicChartLieRingDot C
  let : LieAlgebra ℝ E := intrinsicChartLieAlgebraDot C
  let W := ordinaryBivariateTaylorCoeffDot (intrinsicActualSymmetricRadialBodyDot C X Y)
  let P := (paperGeneratedPureLieDot (fun k=>W k 0) (fun k=>W 0 k)).toSubmodule
  have hAx := intrinsicAnalyticCLMCurve_preserves_near_dot (intrinsicCurveInverseAdjointDot C X)
    (intrinsicCurve_adjoint_analytic_dot C X hX).2 P
    (fun n v hv=>(intrinsicActualInverseAdjoint_coeff_mem_generated_dot C X Y hX hY n v hv).1)
  have hAy := intrinsicAnalyticCLMCurve_preserves_near_dot (intrinsicCurveInverseAdjointDot C Y)
    (intrinsicCurve_adjoint_analytic_dot C Y hY).2 P
    (fun n v hv=>(intrinsicActualInverseAdjoint_coeff_mem_generated_dot C X Y hX hY n v hv).2)
  filter_upwards [hAx,hAy,intrinsicCurve_conjugation_near_dot C X hX,
    intrinsicCurve_conjugation_near_dot C Y hY] with t hx hy hcx hcy
  have hFX : intrinsicCurveForwardAdjointDot C X t*intrinsicCurveInverseAdjointDot C X t=1 := by
    have hi : DifferentiableAt ℝ (oneParamActualGroupConjugationDot C ((X t)⁻¹)⁻¹) 0 := by
      simpa only [inv_inv] using hcx.1
    simpa only [inv_inv,intrinsicCurveForwardAdjointDot,intrinsicCurveInverseAdjointDot,
      ContinuousLinearMap.mul_def] using! oneParamActualGroupAd_inv_left_dot C hcx.2 hi
  have hFY : intrinsicCurveForwardAdjointDot C Y t*intrinsicCurveInverseAdjointDot C Y t=1 := by
    have hi : DifferentiableAt ℝ (oneParamActualGroupConjugationDot C ((Y t)⁻¹)⁻¹) 0 := by
      simpa only [inv_inv] using hcy.1
    simpa only [inv_inv,intrinsicCurveForwardAdjointDot,intrinsicCurveInverseAdjointDot,
      ContinuousLinearMap.mul_def] using! oneParamActualGroupAd_inv_left_dot C hcy.2 hi
  intro v hv
  exact ⟨hx v hv,intrinsicInversePair_preserves_forward_dot P _ _ hFX hx v hv,
    hy v hv,intrinsicInversePair_preserves_forward_dot P _ _ hFY hy v hv⟩

/-- All three literal pure ordinary left fields take values
in the same genuine generated Lie subalgebra near zero. -/
theorem intrinsicActualPureLeftBodies_near_mem_generated_dot (X Y : ℝ→G)
    (hX : PaperAnalyticGroupCurveDot C X) (hY : PaperAnalyticGroupCurveDot C Y) :
    letI : LieRing E := intrinsicChartLieRingDot C
    letI : LieAlgebra ℝ E := intrinsicChartLieAlgebraDot C
    let W := ordinaryBivariateTaylorCoeffDot (intrinsicActualSymmetricRadialBodyDot C X Y)
    let P := paperGeneratedPureLieDot (fun k=>W k 0) (fun k=>W 0 k)
    ∀ᶠ t : ℝ in 𝓝 0,
      intrinsicCurveLeftBodyDot C X t∈P ∧ intrinsicCurveLeftBodyDot C Y t∈P ∧
      intrinsicCurveLeftBodyDot C (fun s=>Y s*Y s) t∈P := by
  let : LieRing E := intrinsicChartLieRingDot C
  let : LieAlgebra ℝ E := intrinsicChartLieAlgebraDot C
  let W := ordinaryBivariateTaylorCoeffDot (intrinsicActualSymmetricRadialBodyDot C X Y)
  let U := fun k=>W k 0
  let V := fun k=>W 0 k
  let P := (paperGeneratedPureLieDot U V).toSubmodule
  have hc : IsClosed (P : Set E) := P.isClosed_of_finiteDimensional
  have hX' := ordinaryTaylorCoeff_eventually_mem_closedSubmodule_dot
    (intrinsicCurveLeftBodyDot C X) P hc (intrinsicCurve_leftBody_analytic_dot C X hX)
    (fun n=>intrinsicPureGrade_le_generated_dot C U V (n+1) 0
      (intrinsicActualPureLeftBodies_grade_dot C X Y hX hY n).1)
  have hY' := ordinaryTaylorCoeff_eventually_mem_closedSubmodule_dot
    (intrinsicCurveLeftBodyDot C Y) P hc (intrinsicCurve_leftBody_analytic_dot C Y hY)
    (fun n=>intrinsicPureGrade_le_generated_dot C U V 0 (n+1)
      (intrinsicActualPureLeftBodies_grade_dot C X Y hX hY n).2.1)
  have hYY' := ordinaryTaylorCoeff_eventually_mem_closedSubmodule_dot
    (intrinsicCurveLeftBodyDot C (fun s=>Y s*Y s)) P hc
    (intrinsicCurve_leftBody_analytic_dot C _ (intrinsicAnalyticCurve_square_dot C Y hY))
    (fun n=>intrinsicPureGrade_le_generated_dot C U V 0 (n+1)
      (intrinsicActualPureLeftBodies_grade_dot C X Y hX hY n).2.2)
  exact hX'.and (hY'.and hYY')

#print axioms intrinsicAnalyticCurve_square_dot
#print axioms intrinsicActualCurveRadial_leftCoeff_dot
#print axioms intrinsicActualPureRadialBodies_grade_dot
#print axioms intrinsicActualPureLeftBodies_grade_dot
#print axioms intrinsicActualInverseAdjoint_coeff_grade_dot
#print axioms intrinsicPureGrade_le_generated_dot
#print axioms intrinsicPureGradeMap_mem_generated_dot
#print axioms intrinsicActualInverseAdjoint_coeff_mem_generated_dot
#print axioms intrinsicAnalyticCLMCurve_preserves_near_dot
#print axioms intrinsicInversePair_preserves_forward_dot
#print axioms intrinsicActualBothAdjoints_near_preserve_generated_dot
#print axioms intrinsicActualPureLeftBodies_near_mem_generated_dot
end Wigner.Supplement51.Parametric
