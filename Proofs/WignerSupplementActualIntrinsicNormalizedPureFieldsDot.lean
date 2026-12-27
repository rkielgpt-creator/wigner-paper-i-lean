module
public import WignerSupplementActualIntrinsicPureFieldsPreservationDot
public import WignerSupplementActualPureTaylorSampleDataDot

@[expose] public section

/-! Actual intrinsic ordinary and radial fields in the same
genuine admissible maximum basis. The physical scale is the
literal scale of the original curve (or actual Y² curve);
the pure word coefficient identity is exact. The actual
graded-tail estimate gives uniform geometric coefficients for
all three ordinary left fields with the necessary extra
physical scale power. -/
noncomputable section
namespace Wigner.Supplement51.Parametric
open Wigner.SupplementPV Wigner.SupplementPV.AnalyticWordControlDot WignerPaperISteinStreet
open Set Filter
open scoped Topology ContDiff BigOperators

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E)

def intrinsicBasisAmbientCoordinateDot {L J : Type*} [AddCommGroup L] [Module ℝ L]
    [Fintype J] [DecidableEq J] (b : Module.Basis J ℝ L) (q : E→ₗ[ℝ]L) :
    E→L[ℝ](J→ℝ) :=
  (b.equivFun.toLinearMap.comp q).toContinuousLinearMap

@[simp] theorem intrinsicBasisAmbientCoordinate_apply_dot {L J : Type*}
    [AddCommGroup L] [Module ℝ L] [Fintype J] [DecidableEq J]
    (b : Module.Basis J ℝ L) (q : E→ₗ[ℝ]L) (x : E) :
    intrinsicBasisAmbientCoordinateDot b q x=b.equivFun (q x) := rfl

def intrinsicActualBasisLeftBodyDot {L J : Type*} [AddCommGroup L] [Module ℝ L]
    [Fintype J] [DecidableEq J] (b : Module.Basis J ℝ L) (q : E→ₗ[ℝ]L)
    (Z : ℝ→G) (t : ℝ) : J→ℝ :=
  intrinsicBasisAmbientCoordinateDot b q (intrinsicCurveLeftBodyDot C Z t)

def intrinsicActualBasisRadialBodyDot {L J : Type*} [AddCommGroup L] [Module ℝ L]
    [Fintype J] [DecidableEq J] (b : Module.Basis J ℝ L) (q : E→ₗ[ℝ]L)
    (Z : ℝ→G) (t : ℝ) : J→ℝ :=
  intrinsicBasisAmbientCoordinateDot b q (intrinsicCurveRadialBodyDot C Z t)

def intrinsicSelectedHalfCurveDot (X Y : ℝ→G) (δ η : ℝ) (axis : Bool) : ℝ→G :=
  if axis then (fun t=>X (δ*t)) else (fun t=>Y (η*t))

def intrinsicSelectedPureCurveDot (X Y : ℝ→G) (δ η : ℝ) (axis : Bool) : ℝ→G :=
  if axis then (fun t=>X (δ*t)) else (fun t=>Y (η*t)*Y (η*t))

theorem intrinsicAnalyticCurve_scale_dot (Z : ℝ→G) (hZ : PaperAnalyticGroupCurveDot C Z)
    (s : ℝ) : PaperAnalyticGroupCurveDot C (fun t=>Z (s*t)) := by
  have hs : AnalyticAt ℝ (fun t : ℝ=>s*t) 0 := analyticAt_const.mul analyticAt_id
  have hA : AnalyticAt ℝ (fun t=>C.chart (Z t)) ((fun t : ℝ=>s*t) 0) := by
    simpa only [mul_zero] using hZ.analytic
  exact ⟨by simp [hZ.identity],hZ.continuous.comp (continuous_const.mul continuous_id),hA.comp hs⟩

/-- Actual scaled left increment differentiation, with
the physical parameter s and the actual group curve. -/
theorem intrinsicCurve_scaled_left_near_dot (Z : ℝ→G) (hZ : PaperAnalyticGroupCurveDot C Z)
    (s : ℝ) :
    intrinsicCurveLeftBodyDot C (fun u=>Z (s*u)) =ᶠ[𝓝 (0:ℝ)]
      (fun t=>s • intrinsicCurveLeftBodyDot C Z (s*t)) := by
  have hT : Tendsto (fun t : ℝ=>s*t) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ=>s*t) := continuous_const.mul continuous_id
    simpa only [mul_zero] using (hc.continuousAt (x:=0)).tendsto
  filter_upwards [hT.eventually (intrinsicCurve_increment_analytic_near_dot C Z hZ)] with t ht
  rw [intrinsicCurveLeftBody_actual_dot]
  exact (oneParamActualScaledLine_leftIncrement_hasDerivAt_dot C (fun _ : ℝ=>Z) 0 s t ht).deriv

theorem intrinsicCurve_scaled_radial_near_dot (Z : ℝ→G) (hZ : PaperAnalyticGroupCurveDot C Z)
    (s : ℝ) :
    intrinsicCurveRadialBodyDot C (fun u=>Z (s*u)) =ᶠ[𝓝 (0:ℝ)]
      (fun t=>intrinsicCurveRadialBodyDot C Z (s*t)) := by
  filter_upwards [intrinsicCurve_scaled_left_near_dot C Z hZ s] with t ht
  simp only [intrinsicCurveRadialBodyDot,ht,smul_smul,mul_comm]

/-- Exact ordinary normalized coefficients of the actual
scaled radial field of an arbitrary actual analytic curve. -/
theorem intrinsicActualBasisRadial_scaled_coeff_dot {L J : Type*}
    [AddCommGroup L] [Module ℝ L] [Fintype J] [DecidableEq J]
    (b : Module.Basis J ℝ L) (q : E→ₗ[ℝ]L) (Z : ℝ→G)
    (hZ : PaperAnalyticGroupCurveDot C Z) (s : ℝ) (n : ℕ) :
    ordinaryTaylorCoeffDot
      (intrinsicActualBasisRadialBodyDot C b q (fun t=>Z (s*t))) n=
      b.equivFun (q (s^n • ordinaryTaylorCoeffDot (intrinsicCurveRadialBodyDot C Z) n)) := by
  unfold intrinsicActualBasisRadialBodyDot
  rw [ordinaryTaylorCoeff_clm_comp_dot (intrinsicBasisAmbientCoordinateDot b q) _
    n (intrinsicCurve_radialBody_analytic_dot C _ (intrinsicAnalyticCurve_scale_dot C Z hZ s)).contDiffAt]
  rw [ordinaryTaylorCoeff_congr_dot (intrinsicCurve_scaled_radial_near_dot C Z hZ s) n,
    ordinaryTaylorCoeff_actual_scale_dot (intrinsicCurveRadialBodyDot C Z)
      (intrinsicCurve_radialBody_analytic_dot C Z hZ) s n]
  rfl

/-- Exact ordinary normalized LEFT field coefficient, where the
actual extra s factor makes its degree n+1, not n. -/
theorem intrinsicActualBasisLeft_scaled_coeff_dot {L J : Type*}
    [AddCommGroup L] [Module ℝ L] [Fintype J] [DecidableEq J]
    (b : Module.Basis J ℝ L) (q : E→ₗ[ℝ]L) (Z : ℝ→G)
    (hZ : PaperAnalyticGroupCurveDot C Z) (s : ℝ) (n : ℕ) :
    ordinaryTaylorCoeffDot
      (intrinsicActualBasisLeftBodyDot C b q (fun t=>Z (s*t))) n=
      b.equivFun (q (s^(n+1) • ordinaryTaylorCoeffDot (intrinsicCurveLeftBodyDot C Z) n)) := by
  unfold intrinsicActualBasisLeftBodyDot
  rw [ordinaryTaylorCoeff_clm_comp_dot (intrinsicBasisAmbientCoordinateDot b q) _
    n (intrinsicCurve_leftBody_analytic_dot C _ (intrinsicAnalyticCurve_scale_dot C Z hZ s)).contDiffAt]
  rw [ordinaryTaylorCoeff_congr_dot (intrinsicCurve_scaled_left_near_dot C Z hZ s) n]
  let A : E→L[ℝ]E := s • ContinuousLinearMap.id ℝ E
  have hs : AnalyticAt ℝ (fun t : ℝ=>s*t) 0 := analyticAt_const.mul analyticAt_id
  have ha : AnalyticAt ℝ (intrinsicCurveLeftBodyDot C Z) ((fun t : ℝ=>s*t) 0) := by
    simpa only [mul_zero] using intrinsicCurve_leftBody_analytic_dot C Z hZ
  have he :
      ordinaryTaylorCoeffDot (fun t=>s • intrinsicCurveLeftBodyDot C Z (s*t)) n=
      s^(n+1) • ordinaryTaylorCoeffDot (intrinsicCurveLeftBodyDot C Z) n := by
    change ordinaryTaylorCoeffDot (fun t=>A (intrinsicCurveLeftBodyDot C Z (s*t))) n=_
    have hScaled : AnalyticAt ℝ (fun t => intrinsicCurveLeftBodyDot C Z (s*t)) 0 :=
      ha.comp hs
    rw [ordinaryTaylorCoeff_clm_comp_dot A _ n hScaled.contDiffAt,
      ordinaryTaylorCoeff_actual_scale_dot (intrinsicCurveLeftBodyDot C Z)
        (intrinsicCurve_leftBody_analytic_dot C Z hZ) s n]
    change s • (s^n • ordinaryTaylorCoeffDot (intrinsicCurveLeftBodyDot C Z) n) = _
    rw [smul_smul,pow_succ']
  rw [he]
  rfl

/-- The exact two original pure coefficient arrays in the
actual scaled radial basis fields. The second array is for the
literal square Y². This is the interface to the already proved
generic selected-word coordinate and finite sampled-rank lemmas. -/
theorem intrinsicActualBasisRadial_pure_coeff_dot {L J : Type*}
    [AddCommGroup L] [Module ℝ L] [Fintype J] [DecidableEq J]
    (b : Module.Basis J ℝ L) (q : E→ₗ[ℝ]L) (X Y : ℝ→G)
    (hX : PaperAnalyticGroupCurveDot C X) (hY : PaperAnalyticGroupCurveDot C Y)
    (δ η : ℝ) (n : ℕ) :
    let W := ordinaryBivariateTaylorCoeffDot (intrinsicActualSymmetricRadialBodyDot C X Y)
    ordinaryTaylorCoeffDot
      (intrinsicActualBasisRadialBodyDot C b q (intrinsicSelectedPureCurveDot X Y δ η true)) n=
        b.equivFun (q (δ^n • W n 0)) ∧
    ordinaryTaylorCoeffDot
      (intrinsicActualBasisRadialBodyDot C b q (intrinsicSelectedPureCurveDot X Y δ η false)) n=
        b.equivFun (q (η^n • W 0 n)) := by
  let W := ordinaryBivariateTaylorCoeffDot (intrinsicActualSymmetricRadialBodyDot C X Y)
  have hYY := intrinsicAnalyticCurve_square_dot C Y hY
  have hx : ordinaryTaylorCoeffDot (intrinsicCurveRadialBodyDot C X) n = W n 0 := by
    rw [←ordinaryTaylorCoeff_congr_dot (intrinsicActualCurveRadialIncrementBody_near_eq_dot C X hX) n]
    exact (intrinsicActualSymmetricRadialBody_pure_coeffs_dot C X Y hX hY n).1.symm
  have hy : ordinaryTaylorCoeffDot (intrinsicCurveRadialBodyDot C (fun t=>Y t*Y t)) n = W 0 n := by
    rw [←ordinaryTaylorCoeff_congr_dot (intrinsicActualCurveRadialIncrementBody_near_eq_dot C _ hYY) n]
    exact (intrinsicActualSymmetricRadialBody_pure_coeffs_dot C X Y hX hY n).2.symm
  refine ⟨?_,?_⟩
  · change ordinaryTaylorCoeffDot (intrinsicActualBasisRadialBodyDot C b q (fun t=>X (δ*t))) n=_
    rw [intrinsicActualBasisRadial_scaled_coeff_dot C b q X hX δ n,hx]
  · change ordinaryTaylorCoeffDot
      (intrinsicActualBasisRadialBodyDot C b q (fun t=>(fun u=>Y u*Y u) (η*t))) n=_
    rw [intrinsicActualBasisRadial_scaled_coeff_dot C b q _ hYY η n,hy]

/-- Uniform actual norm of any scaled coefficient in its true
degree downspan. This is exactly the generic graded-tail
estimate, with the finite-dimensional ambient coordinate
retraction. No additional frame-size or ambient inverse bound. -/
theorem intrinsicAdmissibleFrame_scaledCoeff_norm_dot {L I J : Type*}
    [LieRing L] [LieAlgebra ℝ L] [Fintype I] [Fintype J] [DecidableEq J]
    (b : Module.Basis J ℝ L) (q : E→ₗ[ℝ]L)
    (v : I→L) (deg : I→ℕ×ℕ) (hTail : gradedUniformFrameTailBoundDot b v deg)
    (ρ Cframe : ℝ) (hρ : ρ≤1) :
    ∃ M : ℝ, 0≤M ∧ ∀ F : PaperAdmissibleScaledFrameDot b v deg ρ Cframe,
      ∀ i j : ℕ,∀ x : E,q x∈weightedDownspanDot ℝ v deg i j →
      ‖intrinsicBasisAmbientCoordinateDot (paperAdmissibleFrameBasisDot b v deg F) q
        ((F.δ^i*F.η^j)•x)‖≤M*‖x‖ := by
  classical
  obtain ⟨B,hB,hbound⟩ := hTail
  let R : E→L[ℝ](J→ℝ) := ((gradedBasisCoordDot b).comp q).toContinuousLinearMap
  let M := B*‖R‖
  let D₁ := ∑ k : I,(deg k).1
  let D₂ := ∑ k : I,(deg k).2
  have hD (k : I) : (deg k).1≤D₁ ∧ (deg k).2≤D₂ :=
    ⟨Finset.single_le_sum (fun l _=>Nat.zero_le (deg l).1) (Finset.mem_univ k),
      Finset.single_le_sum (fun l _=>Nat.zero_le (deg l).2) (Finset.mem_univ k)⟩
  refine ⟨M,by dsimp [M]; positivity,?_⟩
  intro F i j x hx
  have hδ : F.δ∈Ioc (0:ℝ) 1 := ⟨F.hδ,F.hdρ.trans hρ⟩
  have hη : F.η∈Ioc (0:ℝ) 1 := ⟨F.hη,F.heρ.trans hρ⟩
  have hδpos := F.hδ
  have hηpos := F.hη
  have hδp : F.δ^(i-D₁)≤1 := by
    simpa only [pow_zero] using pow_right_anti₀ F.hδ.le hδ.2 (Nat.zero_le (i-D₁))
  have hηp : F.η^(j-D₂)≤1 := by
    simpa only [pow_zero] using pow_right_anti₀ F.hη.le hη.2 (Nat.zero_le (j-D₂))
  have hRef : ‖gradedBasisCoordDot b (q x)‖≤‖R‖*‖x‖ := R.le_opNorm x
  let w := gradedScaledWordDot v deg F.δ F.η
  have hN : ‖gradedFrameCoordDot b w F.pick ((F.δ^i*F.η^j)•q x)‖≤M*‖x‖ := by
    apply (pi_norm_le_iff_of_nonneg (show 0≤M*‖x‖ by dsimp [M]; positivity)).mpr
    intro l
    rw [Real.norm_eq_abs]
    calc
      _ ≤ B*‖gradedBasisCoordDot b (q x)‖*F.δ^(i-D₁)*F.η^(j-D₂) :=
        hbound D₁ D₂ hD F.δ F.η hδ hη i j (q x) hx F.pick F.maximal F.nonsing l
      _ ≤ B*(‖R‖*‖x‖)*F.δ^(i-D₁)*F.η^(j-D₂) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hRef hB) (by positivity)) (by positivity)
      _ ≤ B*(‖R‖*‖x‖)*1*1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hδp (by positivity)) hηp (by positivity) (by positivity)
      _ = M*‖x‖ := by dsimp [M]; ring
  simpa only [paperAdmissibleFrameBasisDot,intrinsicBasisAmbientCoordinate_apply_dot,
    paperFrameBasis_equivFun_dot,map_smul,w] using hN

/-- The three actual normalized left fields (X, Y half, Y² pure)
in a single already selected admissible frame family have
uniform ordinary Taylor coefficients on every independent pair
of positive scales. The actual grade shift n+1 is retained. -/
theorem intrinsicActualBasisLeftBodies_uniform_geometric_dot {m : ℕ}
    (X Y : ℝ→G) (hX : PaperAnalyticGroupCurveDot C X) (hY : PaperAnalyticGroupCurveDot C Y) :
    letI : LieRing E := intrinsicChartLieRingDot C
    letI : LieAlgebra ℝ E := intrinsicChartLieAlgebraDot C
    let W := ordinaryBivariateTaylorCoeffDot (intrinsicActualSymmetricRadialBodyDot C X Y)
    let U := fun k=>W k 0
    let V := fun k=>W 0 k
    let P := paperGeneratedPureLieDot U V
    ∀ q : E→ₗ[ℝ]P,(∀ z : P,q (z:E)=z)→
      ∀ b : Module.Basis (Fin m) ℝ P,∀ S : Finset PureBigradedBracketWordDot,
        let v := fun k : S=>paperGeneratedPureWordDot U V k
        let deg := fun k : S=>pureWordDegreeDot k
        (∀ i j,weightedDownspanDot ℝ (paperGeneratedPureWordDot U V) pureWordDegreeDot i j =
          weightedDownspanDot ℝ v deg i j) →
        gradedUniformFrameTailBoundDot b v deg →
        ∀ ρ Cframe : ℝ,ρ≤1 →
        ∃ M K : ℝ,0≤M ∧ 1≤K ∧
          ∀ F : PaperAdmissibleScaledFrameDot b v deg ρ Cframe,∀ n : ℕ,
            let bF := paperAdmissibleFrameBasisDot b v deg F
            ‖ordinaryTaylorCoeffDot (intrinsicActualBasisLeftBodyDot C bF q (fun t=>X (F.δ*t))) n‖≤M*K^n ∧
            ‖ordinaryTaylorCoeffDot (intrinsicActualBasisLeftBodyDot C bF q (fun t=>Y (F.η*t))) n‖≤M*K^n ∧
            ‖ordinaryTaylorCoeffDot (intrinsicActualBasisLeftBodyDot C bF q
              (fun t=>Y (F.η*t)*Y (F.η*t))) n‖≤M*K^n := by
  let : LieRing E := intrinsicChartLieRingDot C
  let : LieAlgebra ℝ E := intrinsicChartLieAlgebraDot C
  dsimp only
  intro q hq b S hdown hTail ρ Cframe hρ
  let W := ordinaryBivariateTaylorCoeffDot (intrinsicActualSymmetricRadialBodyDot C X Y)
  let U := fun k=>W k 0
  let V := fun k=>W 0 k
  let v := fun k : S=>paperGeneratedPureWordDot U V k
  let deg := fun k : S=>pureWordDegreeDot k
  have hYY := intrinsicAnalyticCurve_square_dot C Y hY
  obtain ⟨A,hA,hFrame⟩ := intrinsicAdmissibleFrame_scaledCoeff_norm_dot b q v deg hTail ρ Cframe hρ
  obtain ⟨CX,KX,hCX,hKX,hGX⟩ := ordinaryTaylorCoeff_analytic_geometric_dot
    (intrinsicCurveLeftBodyDot C X) (intrinsicCurve_leftBody_analytic_dot C X hX)
  obtain ⟨CY,KY,hCY,hKY,hGY⟩ := ordinaryTaylorCoeff_analytic_geometric_dot
    (intrinsicCurveLeftBodyDot C Y) (intrinsicCurve_leftBody_analytic_dot C Y hY)
  obtain ⟨CZ,KZ,hCZ,hKZ,hGZ⟩ := ordinaryTaylorCoeff_analytic_geometric_dot
    (intrinsicCurveLeftBodyDot C (fun t=>Y t*Y t)) (intrinsicCurve_leftBody_analytic_dot C _ hYY)
  let K := max KX (max KY KZ)
  let B₀ := CX+CY+CZ
  have hK : 1≤K := hKX.trans (le_max_left _ _)
  have hB₀ : 0≤B₀ := by dsimp [B₀]; linarith
  have hNormX (n : ℕ) : ‖ordinaryTaylorCoeffDot (intrinsicCurveLeftBodyDot C X) n‖≤B₀*K^n :=
    (hGX n).trans (mul_le_mul (by dsimp [B₀]; linarith)
      (pow_le_pow_left₀ (zero_le_one.trans hKX) (le_max_left _ _) n) (by positivity) hB₀)
  have hNormY (n : ℕ) : ‖ordinaryTaylorCoeffDot (intrinsicCurveLeftBodyDot C Y) n‖≤B₀*K^n :=
    (hGY n).trans (mul_le_mul (by dsimp [B₀]; linarith)
      (pow_le_pow_left₀ (zero_le_one.trans hKY) ((le_max_left KY KZ).trans (le_max_right KX _)) n)
      (by positivity) hB₀)
  have hNormZ (n : ℕ) : ‖ordinaryTaylorCoeffDot (intrinsicCurveLeftBodyDot C (fun t=>Y t*Y t)) n‖≤B₀*K^n :=
    (hGZ n).trans (mul_le_mul (by dsimp [B₀]; linarith)
      (pow_le_pow_left₀ (zero_le_one.trans hKZ) ((le_max_right KY KZ).trans (le_max_right KX _)) n)
      (by positivity) hB₀)
  have hGrade (n : ℕ) :
      q (ordinaryTaylorCoeffDot (intrinsicCurveLeftBodyDot C X) n)∈weightedDownspanDot ℝ v deg (n+1) 0 ∧
      q (ordinaryTaylorCoeffDot (intrinsicCurveLeftBodyDot C Y) n)∈weightedDownspanDot ℝ v deg 0 (n+1) ∧
      q (ordinaryTaylorCoeffDot (intrinsicCurveLeftBodyDot C (fun t=>Y t*Y t)) n)∈
        weightedDownspanDot ℝ v deg 0 (n+1) := by
    have h := intrinsicActualPureLeftBodies_grade_dot C X Y hX hY n
    dsimp only at h
    rw [intrinsicChartBracket_forget_eq_lie_dot C] at h
    refine ⟨?_,?_,?_⟩
    · rw [←hdown]
      exact paperGeneratedPureGrade_projected_downspan_dot U V q hq (n+1) 0 _ h.1
    · rw [←hdown]
      exact paperGeneratedPureGrade_projected_downspan_dot U V q hq 0 (n+1) _ h.2.1
    · rw [←hdown]
      exact paperGeneratedPureGrade_projected_downspan_dot U V q hq 0 (n+1) _ h.2.2
  refine ⟨A*B₀,K,mul_nonneg hA hB₀,hK,?_⟩
  intro F n
  let bF := paperAdmissibleFrameBasisDot b v deg F
  refine ⟨?_,?_,?_⟩
  · change ‖ordinaryTaylorCoeffDot (intrinsicActualBasisLeftBodyDot C bF q (fun t=>X (F.δ*t))) n‖≤_
    rw [intrinsicActualBasisLeft_scaled_coeff_dot C bF q X hX F.δ n]
    have hh := hFrame F (n+1) 0 _ (hGrade n).1
    simp only [pow_zero,mul_one,intrinsicBasisAmbientCoordinate_apply_dot] at hh
    exact hh.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hNormX n) hA)
  · change ‖ordinaryTaylorCoeffDot (intrinsicActualBasisLeftBodyDot C bF q (fun t=>Y (F.η*t))) n‖≤_
    rw [intrinsicActualBasisLeft_scaled_coeff_dot C bF q Y hY F.η n]
    have hh := hFrame F 0 (n+1) _ (hGrade n).2.1
    simp only [pow_zero,one_mul,intrinsicBasisAmbientCoordinate_apply_dot] at hh
    exact hh.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hNormY n) hA)
  · change ‖ordinaryTaylorCoeffDot (intrinsicActualBasisLeftBodyDot C bF q
        (fun t=>(fun u=>Y u*Y u) (F.η*t))) n‖≤_
    rw [intrinsicActualBasisLeft_scaled_coeff_dot C bF q _ hYY F.η n]
    have hh := hFrame F 0 (n+1) _ (hGrade n).2.2
    simp only [pow_zero,one_mul,intrinsicBasisAmbientCoordinate_apply_dot] at hh
    exact hh.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hNormZ n) hA)

#print axioms intrinsicBasisAmbientCoordinate_apply_dot
#print axioms intrinsicAnalyticCurve_scale_dot
#print axioms intrinsicCurve_scaled_left_near_dot
#print axioms intrinsicCurve_scaled_radial_near_dot
#print axioms intrinsicActualBasisRadial_scaled_coeff_dot
#print axioms intrinsicActualBasisLeft_scaled_coeff_dot
#print axioms intrinsicActualBasisRadial_pure_coeff_dot
#print axioms intrinsicAdmissibleFrame_scaledCoeff_norm_dot
#print axioms intrinsicActualBasisLeftBodies_uniform_geometric_dot
end Wigner.Supplement51.Parametric
