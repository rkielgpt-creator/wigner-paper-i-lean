module
public import WignerSupplementActualSignedRightFieldGeometricDot

@[expose] public section

/-! Uniform geometric ordinary coefficients for the actual
individual half curves, in the SAME maximum frame used by the
actual pure X/Y² sampled rank. The half Y grade is genuine
(source14), not a second family of generators or a second frame.
The analytic norm of the original coefficients and the actual
finite degree-filtered frame tail yield the estimate. -/
noncomputable section
namespace Flandrin.Graph
open Wigner.SupplementPV.AnalyticWordControlDot WignerPaperISteinStreet Matrix Set
open scoped Matrix.Norms.Operator ContDiff Topology BigOperators
attribute [local instance 2000] LieRing.ofAssociativeRing
attribute [local instance 2000] LieAlgebra.ofAssociativeAlgebra

abbrev paperGeometryCLM (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] := A →L[ℝ] B

/-- Uniform true scaled-coordinate estimate for any ambient
coefficient in its actual finite degree downset. In particular
this applies to both original half radial coefficients. -/
theorem paperActualAdmissibleFrame_scaledCoeff_norm_dot {d m : ℕ} {I : Type*} [Fintype I]
    (G : LieSubalgebra ℝ (Mat d)) (b : Module.Basis (Fin m) ℝ G) (q : Mat d→ₗ[ℝ] G)
    (v : I→G) (deg : I→ℕ×ℕ) (hTail : gradedUniformFrameTailBoundDot b v deg)
    (ρ Cframe : ℝ) (hρ : ρ≤1) :
    ∃ C : ℝ,0≤C ∧ ∀ F : PaperAdmissibleScaledFrameDot b v deg ρ Cframe,
      ∀ i j : ℕ,∀ x : Mat d,q x∈weightedDownspanDot ℝ v deg i j →
      ‖paperBasisAmbientCoordinateDot G (paperAdmissibleFrameBasisDot b v deg F) q
        ((F.δ^i*F.η^j)•x)‖≤C*‖x‖ := by
  classical
  obtain ⟨B,hB,hbound⟩ := hTail
  let R : paperGeometryCLM (Mat d) (Fin m→ℝ) := ((gradedBasisCoordDot b).comp q).toContinuousLinearMap
  let C := B*‖R‖
  let D₁ := ∑ k : I,(deg k).1
  let D₂ := ∑ k : I,(deg k).2
  have hD (k : I) : (deg k).1≤D₁ ∧ (deg k).2≤D₂ :=
    ⟨Finset.single_le_sum (fun l _=>Nat.zero_le (deg l).1) (Finset.mem_univ k),
      Finset.single_le_sum (fun l _=>Nat.zero_le (deg l).2) (Finset.mem_univ k)⟩
  refine ⟨C,by dsimp [C]; positivity,?_⟩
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
  have hN : ‖gradedFrameCoordDot b w F.pick ((F.δ^i*F.η^j)•q x)‖≤C*‖x‖ := by
    apply (pi_norm_le_iff_of_nonneg (show 0≤C*‖x‖ by dsimp [C]; positivity)).mpr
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
      _ = C*‖x‖ := by dsimp [C]; ring
  simpa only [paperAdmissibleFrameBasisDot,paperBasisAmbientCoordinate_apply_dot,
    paperFrameBasis_equivFun_dot,map_smul,w] using hN

/-- The literal half X/Y curves have uniformly geometric actual
normalized radial coefficients in every admissible same frame.
This proves the geometric half-field input for the signed word;
the pure square rank source remains unchanged. -/
theorem paperActualSelectedHalfRadial_uniform_geometric_dot {d m : ℕ}
    (X Y : ℝ→Mat d) (hX : AnalyticAt ℝ X 0) (hY : AnalyticAt ℝ Y 0)
    (hX₀ : X 0=1) (hY₀ : Y 0=1) :
    let W := ordinaryBivariateTaylorCoeffDot (paperActualSymmetricMatrixBodyDot X Y)
    let A := fun k=>W k 0
    let B := fun k=>W 0 k
    let G := paperGeneratedPureLieDot A B
    ∀ q : Mat d→ₗ[ℝ] G,(∀ z : G,q (z:Mat d)=z)→
      ∀ b : Module.Basis (Fin m) ℝ G,∀ S : Finset PureBigradedBracketWordDot,
        let v := fun k : S=>paperGeneratedPureWordDot A B k
        let deg := fun k : S=>pureWordDegreeDot k
        (∀ i j,weightedDownspanDot ℝ (paperGeneratedPureWordDot A B) pureWordDegreeDot i j =
          weightedDownspanDot ℝ v deg i j) →
        gradedUniformFrameTailBoundDot b v deg →
        ∀ ρ Cframe : ℝ,ρ≤1 →
          paperUniformTaylorGeomBoundDot
            (fun p : (PaperAdmissibleScaledFrameDot b v deg ρ Cframe)×Bool=>
              paperActualBasisRadialDot G (paperAdmissibleFrameBasisDot b v deg p.1) q
                (paperActualSelectedHalfCurveDot X Y p.1.δ p.1.η p.2)) := by
  dsimp only
  intro q hq b S hdown hTail ρ Cframe hρ
  let W := ordinaryBivariateTaylorCoeffDot (paperActualSymmetricMatrixBodyDot X Y)
  let A := fun k=>W k 0
  let B := fun k=>W 0 k
  let G := paperGeneratedPureLieDot A B
  let v := fun k : S=>paperGeneratedPureWordDot A B k
  let deg := fun k : S=>pureWordDegreeDot k
  let F := PaperAdmissibleScaledFrameDot b v deg ρ Cframe
  let bF := fun f : F=>paperAdmissibleFrameBasisDot b v deg f
  obtain ⟨C,hC,hFrame⟩ := paperActualAdmissibleFrame_scaledCoeff_norm_dot G b q v deg hTail ρ Cframe hρ
  obtain ⟨CX,KX,hCX,hKX,hGX⟩ := ordinaryTaylorCoeff_analytic_geometric_dot
    (paperMatrixRadialBodyDot X) (paperMatrixRadialBody_analytic_dot X hX hX₀)
  obtain ⟨CY,KY,hCY,hKY,hGY⟩ := ordinaryTaylorCoeff_analytic_geometric_dot
    (paperMatrixRadialBodyDot Y) (paperMatrixRadialBody_analytic_dot Y hY hY₀)
  let K := max KX KY
  let B₀ := CX+CY
  have hK : 1≤K := hKX.trans (le_max_left _ _)
  have hB₀ : 0≤B₀ := by dsimp [B₀]; linarith
  have hNormX (n : ℕ) : ‖ordinaryTaylorCoeffDot (paperMatrixRadialBodyDot X) n‖≤B₀*K^n :=
    (hGX n).trans (mul_le_mul (le_add_of_nonneg_right (zero_le_one.trans hCY))
      (pow_le_pow_left₀ (zero_le_one.trans hKX) (le_max_left _ _) n) (by positivity) hB₀)
  have hNormY (n : ℕ) : ‖ordinaryTaylorCoeffDot (paperMatrixRadialBodyDot Y) n‖≤B₀*K^n :=
    (hGY n).trans (mul_le_mul (le_add_of_nonneg_left (zero_le_one.trans hCX))
      (pow_le_pow_left₀ (zero_le_one.trans hKY) (le_max_right _ _) n) (by positivity) hB₀)
  have hGrade (n : ℕ) :
      q (ordinaryTaylorCoeffDot (paperMatrixRadialBodyDot X) n)∈weightedDownspanDot ℝ v deg n 0 ∧
      q (ordinaryTaylorCoeffDot (paperMatrixRadialBodyDot Y) n)∈weightedDownspanDot ℝ v deg 0 n := by
    have h := paperActualPureRadialBodies_grade_dot X Y hX hY hX₀ hY₀ n
    dsimp only at h
    rw [paperMatrixAd_forget_eq_lie_dot d] at h
    rw [←hdown,←hdown]
    exact ⟨paperGeneratedPureGrade_projected_downspan_dot A B q hq n 0 _ h.1,
      paperGeneratedPureGrade_projected_downspan_dot A B q hq 0 n _ h.2⟩
  refine ⟨C*B₀,K,mul_nonneg hC hB₀,hK,?_⟩
  intro p n
  rcases p with ⟨f,axis⟩
  cases axis
  · change ‖ordinaryTaylorCoeffDot (paperActualBasisRadialDot G (bF f) q (fun t=>Y (f.η*t))) n‖≤_
    rw [paperActualBasisRadial_scaled_coeff_dot G (bF f) q Y hY hY₀ f.η n]
    have hh := hFrame f 0 n _ (hGrade n).2
    simp only [pow_zero,one_mul] at hh
    exact hh.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hNormY n) hC)
  · change ‖ordinaryTaylorCoeffDot (paperActualBasisRadialDot G (bF f) q (fun t=>X (f.δ*t))) n‖≤_
    rw [paperActualBasisRadial_scaled_coeff_dot G (bF f) q X hX hX₀ f.δ n]
    have hh := hFrame f n 0 _ (hGrade n).1
    simp only [pow_zero,mul_one] at hh
    exact hh.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hNormX n) hC)

#print axioms paperActualAdmissibleFrame_scaledCoeff_norm_dot
#print axioms paperActualSelectedHalfRadial_uniform_geometric_dot
end Flandrin.Graph
