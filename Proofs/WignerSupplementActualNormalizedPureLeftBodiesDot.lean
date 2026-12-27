module
public import WignerSupplementActualShiftedScaledLineDot
public import WignerSupplementActualPureLeftBodiesDot

@[expose] public section

/-! Apply the true shifted ordinary left-body derivative
receiver to admissible maximal frames. The additional δ
comes from differentiating X(δt); analogously η for Y(ηt).
The finite-degree tail is applied at bidegree (n+1,0)
or (0,n+1), not falsely at n. The two scales are independent. -/
noncomputable section
namespace Wigner.SupplementPV.AnalyticWordControlDot
open WignerPaperISteinStreet Set
open scoped Topology BigOperators

variable {E L I J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [LieRing L] [LieAlgebra ℝ L]
  [Fintype I] [Fintype J] [DecidableEq J]

theorem paperGuardedFrame_shiftedLineTail_dot
    (f : ℝ → E) (hf : AnalyticAt ℝ f 0)
    (q : E →ₗ[ℝ] L) (b : Module.Basis J ℝ L) (v : I → L) (d : I → ℕ×ℕ)
    (D₁ D₂ : ℕ) (hD : ∀ k : I, (d k).1≤D₁ ∧ (d k).2≤D₂)
    (hW : ∀ n : ℕ, q (ordinaryTaylorCoeffDot f n) ∈ weightedDownspanDot ℝ v d (n+1) 0)
    (hTail : gradedUniformFrameTailBoundDot b v d) :
    ∃ C K : ℝ, 0 ≤ C ∧ 1 ≤ K ∧ ∀ pick : J → I,
      ∀ δ η : ℝ, δ ∈ Ioc 0 1 → η ∈ Ioc 0 1 → ∀ n : ℕ,
        ‖paperGuardedFrameCLMDot q b v d pick δ η
          (δ^(n+1) • ordinaryTaylorCoeffDot f n)‖ ≤ C*K^n*δ^(n-D₁) := by
  classical
  obtain ⟨C₀,K,hC₀,hK,hgeom⟩ := ordinaryTaylorCoeff_analytic_geometric_dot f hf
  have hC₀' : 0 ≤ C₀ := zero_le_one.trans hC₀
  obtain ⟨B,hB,hbound⟩ := hTail
  let A : E →L[ℝ] (J → ℝ) := ((gradedBasisCoordDot b).comp q).toContinuousLinearMap
  let C := B*‖A‖*C₀
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,K,hC,hK,?_⟩
  intro pick δ η hδ hη n
  let w := gradedScaledWordDot v d δ η
  let W := ordinaryTaylorCoeffDot f n
  have hRef : ‖gradedBasisCoordDot b (q W)‖ ≤ ‖A‖*(C₀*K^n) :=
    (A.le_opNorm W).trans (mul_le_mul_of_nonneg_left (hgeom n) (norm_nonneg _))
  have hR : 0 ≤ C*K^n*δ^(n-D₁) := by
    have hd := hδ.1.le
    positivity
  by_cases h : gradedIsMaxFrameDot b w pick ∧ (gradedFrameMatrixDot b w pick).det≠0
  · rw [paperGuardedFrameCLM_of_valid_dot q b v d pick δ η h.1 h.2,
      paperActualFrameCLM_apply_dot,map_smul]
    apply (pi_norm_le_iff_of_nonneg hR).mpr
    intro l
    rw [Real.norm_eq_abs]
    have ht := hbound D₁ D₂ hD δ η hδ hη (n+1) 0 (q W) (hW n) pick h.1 h.2 l
    simp only [pow_zero,Nat.zero_sub,mul_one] at ht
    have hshift : δ^(n+1-D₁) ≤ δ^(n-D₁) :=
      pow_right_anti₀ hδ.1.le hδ.2 (Nat.sub_le_sub_right (Nat.le_succ _) _)
    calc
      _ ≤ B*‖gradedBasisCoordDot b (q W)‖*δ^(n+1-D₁) := ht
      _ ≤ B*(‖A‖*(C₀*K^n))*δ^(n+1-D₁) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRef hB) (pow_nonneg hδ.1.le _)
      _ ≤ B*(‖A‖*(C₀*K^n))*δ^(n-D₁) :=
        mul_le_mul_of_nonneg_left hshift (by positivity)
      _ = _ := by dsimp [C]; ring
  · have hzero : paperGuardedFrameCLMDot q b v d pick δ η = 0 := by
      simp only [paperGuardedFrameCLMDot,ite_eq_right (show ¬
        (gradedIsMaxFrameDot b (gradedScaledWordDot v d δ η) pick ∧
          (gradedFrameMatrixDot b (gradedScaledWordDot v d δ η) pick).det ≠ 0) from h)]
    simp only [hzero, FunLike.coe_zero, Pi.zero_apply, norm_zero]
    exact hR

/-- True one-axis uniform derivatives in every admissible
maximum determinant frame, with exact shifted normalization. -/
theorem paperActualMaxFrameShiftedLine_uniform_dot
    (f : ℝ → E) (hf : AnalyticAt ℝ f 0)
    (q : E →ₗ[ℝ] L) (b : Module.Basis J ℝ L) (v : I → L) (d : I → ℕ×ℕ)
    (T : ℝ) (hT : 1 ≤ T) (D₁ D₂ : ℕ) (hD : ∀ k : I, (d k).1≤D₁ ∧ (d k).2≤D₂)
    (hW : ∀ n : ℕ, q (ordinaryTaylorCoeffDot f n) ∈ weightedDownspanDot ℝ v d (n+1) 0)
    (hTail : gradedUniformFrameTailBoundDot b v d) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ p : ℕ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ pick : J → I, ∀ δ η : ℝ, 0 < δ → δ ≤ ρ → 0 < η → η ≤ ρ →
        gradedIsMaxFrameDot b (gradedScaledWordDot v d δ η) pick →
        (gradedFrameMatrixDot b (gradedScaledWordDot v d δ η) pick).det ≠ 0 →
        ∀ x : ℝ, x ∈ Ioo (-T) T →
          ‖iteratedDeriv p (fun t => gradedFrameCoordDot b (gradedScaledWordDot v d δ η) pick
            (q (δ • f (δ*t)))) x‖ ≤ M := by
  obtain ⟨C,K,hC,hK,hcoef⟩ := paperGuardedFrame_shiftedLineTail_dot f hf q b v d D₁ D₂ hD hW hTail
  obtain ⟨ρ,hρ,hρ₁,hbound⟩ :=
    paperActualShiftedScaledLine_uniformDerivative_dot f hf (paperGuardedFrameCLMDot q b v d)
      C K T hC hK hT D₁ hcoef
  refine ⟨ρ,hρ,hρ₁,?_⟩
  intro p
  obtain ⟨M,hM,h⟩ := hbound p
  refine ⟨M,hM,?_⟩
  intro pick δ η hδ hdρ hη heρ hm hn x hx
  simpa only [paperGuardedFrameCLM_of_valid_dot q b v d pick δ η hm hn,paperActualFrameCLM_apply_dot]
    using h pick δ η hδ hdρ hη heρ x hx

#print axioms paperGuardedFrame_shiftedLineTail_dot
#print axioms paperActualMaxFrameShiftedLine_uniform_dot
end Wigner.SupplementPV.AnalyticWordControlDot

namespace Flandrin.Graph
open Wigner.SupplementPV.AnalyticWordControlDot WignerPaperISteinStreet Set
open scoped Matrix.Norms.Operator Topology ContDiff BigOperators
attribute [local instance 2000] LieRing.ofAssociativeRing
attribute [local instance 2000] LieAlgebra.ofAssociativeAlgebra

/-- Exact projected degree for each ordinary left-body Taylor
coefficient: n+1 in its actual pure direction. -/
theorem paperActualPureLeftBodies_projected_shifted_downspan_dot {d : ℕ} (X Y : ℝ → Mat d)
    (hX : AnalyticAt ℝ X 0) (hY : AnalyticAt ℝ Y 0) (hX₀ : X 0=1) (hY₀ : Y 0=1) :
    let W := ordinaryBivariateTaylorCoeffDot (paperActualSymmetricMatrixBodyDot X Y)
    let A := fun k => W k 0
    let B := fun k => W 0 k
    ∀ q : Mat d →ₗ[ℝ] paperGeneratedPureLieDot A B,
      (∀ z : paperGeneratedPureLieDot A B,q (z:Mat d)=z) → ∀ n : ℕ,
      q (ordinaryTaylorCoeffDot (paperMatrixLeftBodyDot X) n) ∈
        weightedDownspanDot ℝ (paperGeneratedPureWordDot A B) pureWordDegreeDot (n+1) 0 ∧
      q (ordinaryTaylorCoeffDot (paperMatrixLeftBodyDot Y) n) ∈
        weightedDownspanDot ℝ (paperGeneratedPureWordDot A B) pureWordDegreeDot 0 (n+1) := by
  dsimp only
  intro q hq n
  have h := paperActualPureRadialBodies_grade_dot X Y hX hY hX₀ hY₀ (n+1)
  dsimp only at h
  rw [paperMatrixAd_forget_eq_lie_dot d] at h
  have hx : ordinaryTaylorCoeffDot (paperMatrixRadialBodyDot X) (n+1) =
      ordinaryTaylorCoeffDot (paperMatrixLeftBodyDot X) n :=
    ordinaryTaylorCoeff_t_smul_succ_dot _ n (paperMatrixLeftBody_analytic_dot X hX hX₀).contDiffAt
  have hy : ordinaryTaylorCoeffDot (paperMatrixRadialBodyDot Y) (n+1) =
      ordinaryTaylorCoeffDot (paperMatrixLeftBodyDot Y) n :=
    ordinaryTaylorCoeff_t_smul_succ_dot _ n (paperMatrixLeftBody_analytic_dot Y hY hY₀).contDiffAt
  rw [hx,hy] at h
  exact ⟨paperGeneratedPureGrade_projected_downspan_dot _ _ q hq _ _ _ h.1,
    paperGeneratedPureGrade_projected_downspan_dot _ _ q hq _ _ _ h.2⟩

/-- Uniform actual ordinary left velocities of both scaled
curves X(δt), Y(ηt), in the SAME admissible maximum frame of
the SAME selected original pure-word subfamily. This is the
input for a genuinely uniform normalized coordinate ODE. -/
theorem paperActualPureLeftBodies_uniformSelectedFrame_dot {d : ℕ} {J : Type*}
    [Fintype J] [DecidableEq J]
    (X Y : ℝ → Mat d) (hX : AnalyticAt ℝ X 0) (hY : AnalyticAt ℝ Y 0) (hX₀ : X 0=1) (hY₀ : Y 0=1)
    (T : ℝ) (hT : 1 ≤ T) :
    let W := ordinaryBivariateTaylorCoeffDot (paperActualSymmetricMatrixBodyDot X Y)
    let A := fun k => W k 0
    let B := fun k => W 0 k
    let G := paperGeneratedPureLieDot A B
    ∀ q : Mat d →ₗ[ℝ] G, (∀ z : G,q (z:Mat d)=z) →
    ∀ b : Module.Basis J ℝ G, ∀ S : Finset PureBigradedBracketWordDot,
    let v := fun k : S => paperGeneratedPureWordDot A B k
    let deg := fun k : S => pureWordDegreeDot k
    (∀ i j, weightedDownspanDot ℝ (paperGeneratedPureWordDot A B) pureWordDegreeDot i j =
      weightedDownspanDot ℝ v deg i j) →
    gradedUniformFrameTailBoundDot b v deg →
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ p : ℕ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ pick : J → S, ∀ δ η : ℝ, 0 < δ → δ ≤ ρ → 0 < η → η ≤ ρ →
        gradedIsMaxFrameDot b (gradedScaledWordDot v deg δ η) pick →
        (gradedFrameMatrixDot b (gradedScaledWordDot v deg δ η) pick).det ≠ 0 →
        ∀ x : ℝ, x ∈ Ioo (-T) T →
          ‖iteratedDeriv p (fun t => gradedFrameCoordDot b (gradedScaledWordDot v deg δ η) pick
            (q (δ • paperMatrixLeftBodyDot X (δ*t)))) x‖ ≤ M ∧
          ‖iteratedDeriv p (fun t => gradedFrameCoordDot b (gradedScaledWordDot v deg δ η) pick
            (q (η • paperMatrixLeftBodyDot Y (η*t)))) x‖ ≤ M := by
  dsimp only
  intro q hq b S hdown hTail
  let W := ordinaryBivariateTaylorCoeffDot (paperActualSymmetricMatrixBodyDot X Y)
  let A := fun k => W k 0
  let B := fun k => W 0 k
  let v := fun k : S => paperGeneratedPureWordDot A B k
  let deg := fun k : S => pureWordDegreeDot k
  let revdeg := fun k : S => ((deg k).2,(deg k).1)
  have hswap (i j : ℕ) : weightedDownspanDot ℝ v revdeg i j = weightedDownspanDot ℝ v deg j i := by
    unfold weightedDownspanDot
    congr 1
    congr 1
    ext k
    simp only [bidegreeDownsetDot,revdeg,mem_ofPred_eq,and_comm]
  have hW (n : ℕ) := paperActualPureLeftBodies_projected_shifted_downspan_dot X Y hX hY hX₀ hY₀ q hq n
  have hWX (n : ℕ) : q (ordinaryTaylorCoeffDot (paperMatrixLeftBodyDot X) n) ∈
      weightedDownspanDot ℝ v deg (n+1) 0 := by rw [←hdown]; exact (hW n).1
  have hWY (n : ℕ) : q (ordinaryTaylorCoeffDot (paperMatrixLeftBodyDot Y) n) ∈
      weightedDownspanDot ℝ v revdeg (n+1) 0 := by
    rw [hswap,←hdown]
    exact (hW n).2
  let D₁ := ∑ k : S, (deg k).1
  let D₂ := ∑ k : S, (deg k).2
  have hD (k : S) : (deg k).1≤D₁ ∧ (deg k).2≤D₂ :=
    ⟨Finset.single_le_sum (fun l _ => Nat.zero_le (deg l).1) (Finset.mem_univ k),
      Finset.single_le_sum (fun l _ => Nat.zero_le (deg l).2) (Finset.mem_univ k)⟩
  have hDrev (k : S) : (revdeg k).1≤D₂ ∧ (revdeg k).2≤D₁ := ⟨(hD k).2,(hD k).1⟩
  have hTailRev := graded_uniform_scaled_downset_frame_tail_bound_dot b v revdeg
  obtain ⟨rX,hrX,hrX₁,hBX⟩ := paperActualMaxFrameShiftedLine_uniform_dot
    (paperMatrixLeftBodyDot X) (paperMatrixLeftBody_analytic_dot X hX hX₀)
    q b v deg T hT D₁ D₂ hD hWX hTail
  obtain ⟨rY,hrY,hrY₁,hBY⟩ := paperActualMaxFrameShiftedLine_uniform_dot
    (paperMatrixLeftBodyDot Y) (paperMatrixLeftBody_analytic_dot Y hY hY₀)
    q b v revdeg T hT D₂ D₁ hDrev hWY hTailRev
  let ρ := min rX rY
  have hρ : 0 < ρ := lt_min hrX hrY
  have hρX : ρ ≤ rX := min_le_left _ _
  have hρY : ρ ≤ rY := min_le_right _ _
  refine ⟨ρ,hρ,hρX.trans hrX₁,?_⟩
  intro p
  obtain ⟨MX,hMX,hxB⟩ := hBX p
  obtain ⟨MY,hMY,hyB⟩ := hBY p
  refine ⟨MX+MY,add_nonneg hMX hMY,?_⟩
  intro pick δ η hδ hdρ hη heρ hm hn x hx
  have hw : gradedScaledWordDot v revdeg η δ = gradedScaledWordDot v deg δ η := by
    funext k
    simp [gradedScaledWordDot,gradedWordWeightDot,revdeg,mul_comm]
  have hYmax : gradedIsMaxFrameDot b (gradedScaledWordDot v revdeg η δ) pick := by rw [hw]; exact hm
  have hYdet : (gradedFrameMatrixDot b (gradedScaledWordDot v revdeg η δ) pick).det≠0 := by
    rw [hw]; exact hn
  have h₁ := hxB pick δ η hδ (hdρ.trans hρX) hη (heρ.trans hρX) hm hn x hx
  have h₂ := hyB pick η δ hη (heρ.trans hρY) hδ (hdρ.trans hρY) hYmax hYdet x hx
  rw [hw] at h₂
  exact ⟨h₁.trans (le_add_of_nonneg_right hMY),h₂.trans (le_add_of_nonneg_left hMX)⟩

#print axioms paperActualPureLeftBodies_projected_shifted_downspan_dot
#print axioms paperActualPureLeftBodies_uniformSelectedFrame_dot
end Flandrin.Graph
