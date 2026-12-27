module
public import WignerSupplementOneParameterNormalizedFrameDataDot
public import WignerSupplementOneParameterActualGroupAdjointLawDot
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Matrix Set Module
open scoped Matrix Topology BigOperators

/-- The exact continuous bilinear map given by the normalized
brackets of a finite selected frame. No bracket operation is
invented independently of these actual coefficients. -/
def oneParamFrameBilinearFromCoeffsDot {n : ℕ} (c : Fin n→Fin n→Fin n→ℝ) :
    (Fin n→ℝ) →L[ℝ] (Fin n→ℝ) →L[ℝ] (Fin n→ℝ) :=
  ∑ i : Fin n,∑ j : Fin n,
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n=>ℝ) i).smulRight
      ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n=>ℝ) j).smulRight (c i j))

theorem oneParamFrameBilinearFromCoeffs_apply_dot {n : ℕ} (c : Fin n→Fin n→Fin n→ℝ)
    (u v : Fin n→ℝ) :
    oneParamFrameBilinearFromCoeffsDot c u v =
      ∑ i : Fin n,∑ j : Fin n,(u i*v j) • c i j := by
  simp only [oneParamFrameBilinearFromCoeffsDot,FunLike.coe_sum,Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.proj_apply,
    FunLike.coe_smul,Pi.smul_apply,smul_smul]

/-- The bilinear operator norm is bounded by n² times the common
entry-vector cap. This bound remains uniform when the generated
rank n varies below a fixed ambient dimension. -/
theorem oneParamFrameBilinearFromCoeffs_norm_le_dot {n : ℕ} (c : Fin n→Fin n→Fin n→ℝ)
    {M : ℝ} (hM : 0≤M) (hc : ∀ i j,‖c i j‖≤M) :
    ‖oneParamFrameBilinearFromCoeffsDot c‖≤(n:ℝ)^2*M := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (sq_nonneg _) hM)
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (mul_nonneg (sq_nonneg _) hM) (norm_nonneg _))
  intro v
  rw [oneParamFrameBilinearFromCoeffs_apply_dot]
  calc
    _ ≤ ∑ i : Fin n,‖∑ j : Fin n,(u i*v j) • c i j‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin n,∑ j : Fin n,‖(u i*v j) • c i j‖ :=
      Finset.sum_le_sum (fun i _=>norm_sum_le _ _)
    _ ≤ ∑ _i : Fin n,∑ _j : Fin n,‖u‖*‖v‖*M := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul,norm_mul]
      exact mul_le_mul (mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm v j)
        (norm_nonneg _) (norm_nonneg _)) (hc i j) (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by simp [nsmul_eq_mul,pow_two,mul_assoc,mul_comm,mul_left_comm]

theorem oneParamFiniteSpanRank_le_fin_dot {I : Type*} {m : ℕ} (v : I → Fin m→ℝ) :
    oneParamFiniteSpanRankDot v ≤ m := by
  simpa only [oneParamFiniteSpanRankDot,Module.finrank_pi,Fintype.card_fin] using
    Submodule.finrank_le (oneParamFiniteGeneratedSpanDot v)

section Frame
variable {m : ℕ} {f : ℝ→ℝ→Fin m→ℝ} {p : ℝ}
    {B : (Fin m→ℝ)→L[ℝ](Fin m→ℝ)→L[ℝ](Fin m→ℝ)}
    (A : OneParamWordBodyChartDot f p B) (δ x : ℝ)
    (F : oneParamWordPointFrameDot A δ x)

/-- The actual normalized bilinear operation on the pointwise
maximal-volume coordinates. Its reconstruction below is exact,
not an approximate formal Lie algebra. -/
def oneParamNormalizedFrameBilinearDot :
    (Fin (oneParamWordPointRankDot A δ x)→ℝ) →L[ℝ]
      (Fin (oneParamWordPointRankDot A δ x)→ℝ) →L[ℝ] (Fin (oneParamWordPointRankDot A δ x)→ℝ) :=
  oneParamFrameBilinearFromCoeffsDot (oneParamNormalizedBracketInFrameDot A δ x F)

/-- Reconstruction as a continuous linear map for the fixed finite
pointwise frame. No bound on its norm or on an inverse is imposed. -/
def oneParamNormalizedFrameReconstructDot :
    (Fin (oneParamWordPointRankDot A δ x)→ℝ) →L[ℝ] (Fin m→ℝ) :=
  (oneParamFrameSynthesisDot (oneParamWordBodyChartScaledColumnDot A δ x) F.pick).toContinuousLinearMap

theorem oneParamNormalizedFrameReconstruct_injective_dot :
    Function.Injective (oneParamNormalizedFrameReconstructDot A δ x F) := F.synthesis_injective

/-- Bilinear bracket reconstruction for every pair of tangent
vectors, obtained by the exact finite frame-basis expansion. -/
theorem oneParamNormalizedFrameBilinear_reconstruct_dot
    (hx : x ∈ Metric.closedBall p A.table.radius)
    (u v : Fin (oneParamWordPointRankDot A δ x)→ℝ) :
    oneParamNormalizedFrameReconstructDot A δ x F (oneParamNormalizedFrameBilinearDot A δ x F u v) =
      B (oneParamNormalizedFrameReconstructDot A δ x F u)
        (oneParamNormalizedFrameReconstructDot A δ x F v) := by
  let w := oneParamWordBodyChartScaledColumnDot A δ x
  let S := oneParamFrameSynthesisDot w F.pick
  let c := oneParamNormalizedBracketInFrameDot A δ x F
  have hc (i j : Fin (oneParamWordPointRankDot A δ x)) :
      S (c i j) = B (w (F.pick i)) (w (F.pick j)) :=
    oneParamNormalizedBracketInFrame_reconstruct_dot A δ x F hx i j
  change S (oneParamFrameBilinearFromCoeffsDot c u v) = B (S u) (S v)
  rw [oneParamFrameBilinearFromCoeffs_apply_dot,map_sum]
  simp only [map_sum,map_smul,hc]
  change (∑ i : Fin (oneParamWordPointRankDot A δ x),∑ j : Fin (oneParamWordPointRankDot A δ x),
      (u i*v j) • B (w (F.pick i)) (w (F.pick j))) =
    B (∑ i : Fin (oneParamWordPointRankDot A δ x),u i • w (F.pick i))
      (∑ j : Fin (oneParamWordPointRankDot A δ x),v j • w (F.pick j))
  simp only [map_sum,map_smul,FunLike.coe_sum,Finset.sum_apply,FunLike.coe_smul,Pi.smul_apply,
    Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

/-- The actual normalized infinitesimal adjoint operator along the
scaled line body in its one fixed frame. -/
def oneParamNormalizedFrameAdFieldDot (t : ℝ) :
    (Fin (oneParamWordPointRankDot A δ x)→ℝ) →L[ℝ] (Fin (oneParamWordPointRankDot A δ x)→ℝ) :=
  oneParamNormalizedFrameBilinearDot A δ x F (oneParamNormalizedBodyInFrameDot A δ x F t)

theorem oneParamNormalizedBodyInFrame_analytic_dot (hδ : δ ∈ Icc (0:ℝ) 1)
    {t : ℝ} (ht : |t|≤A.radius) (hx : |x-p|≤A.radius) :
    AnalyticAt ℝ (oneParamNormalizedBodyInFrameDot A δ x F) t := by
  have hm : (δ,(t,x-p)) ∈ Icc (0:ℝ) 1 ×ˢ Metric.closedBall (0:ℝ×ℝ) A.radius := by
    refine ⟨hδ,?_⟩
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le ht hx
  have hL : AnalyticAt ℝ (fun y : ℝ => (δ,(y,x-p))) t :=
    analyticAt_const.prod (analyticAt_id.prod analyticAt_const)
  unfold oneParamNormalizedBodyInFrameDot
  apply Finset.analyticAt_fun_sum
  intro k _
  exact ((A.analytic_neighborhood k _ hm).comp (f := fun y : ℝ => (δ,(y,x-p))) (x := t) hL).smul analyticAt_const

theorem oneParamNormalizedFrameAdField_continuousOn_dot (hδ : δ ∈ Icc (0:ℝ) 1)
    (hx : |x-p|≤A.radius) :
    ContinuousOn (oneParamNormalizedFrameAdFieldDot A δ x F) (Icc (-A.radius) A.radius) := by
  intro t ht
  have h := oneParamNormalizedBodyInFrame_analytic_dot A δ x F hδ (abs_le.mpr ht) hx
  exact ((oneParamNormalizedFrameBilinearDot A δ x F).continuous.continuousAt.comp h.continuousAt).continuousWithinAt

/-- Exact intertwining of actual scaled body adjoint and its
normalized finite-frame coefficients. This is the column-level
identity that will feed ODE uniqueness, not a pre-assumed
invariance statement for a group element. -/
theorem oneParamNormalizedFrameAdField_intertwine_dot (hδ : δ ∈ Icc (0:ℝ) 1)
    {t : ℝ} (ht : |t|≤A.radius) (hx : |x-p|≤A.radius) :
    (B (δ • f (δ*t) x)).comp (oneParamNormalizedFrameReconstructDot A δ x F) =
      (oneParamNormalizedFrameReconstructDot A δ x F).comp (oneParamNormalizedFrameAdFieldDot A δ x F t) := by
  have hBall : x ∈ Metric.closedBall p A.table.radius := by
    rw [Metric.mem_closedBall,Real.dist_eq]
    exact hx.trans A.radius_table
  have hb := oneParamNormalizedBodyInFrame_reconstruct_dot A δ x F hδ ht hx
  apply ContinuousLinearMap.ext
  intro v
  change B (δ • f (δ*t) x) (oneParamNormalizedFrameReconstructDot A δ x F v) =
    oneParamNormalizedFrameReconstructDot A δ x F
      (oneParamNormalizedFrameBilinearDot A δ x F (oneParamNormalizedBodyInFrameDot A δ x F t) v)
  rw [oneParamNormalizedFrameBilinear_reconstruct_dot A δ x F hBall]
  change B (δ • f (δ*t) x) (oneParamNormalizedFrameReconstructDot A δ x F v) =
    B (oneParamFrameSynthesisDot (oneParamWordBodyChartScaledColumnDot A δ x) F.pick
      (oneParamNormalizedBodyInFrameDot A δ x F t)) (oneParamNormalizedFrameReconstructDot A δ x F v)
  rw [hb]

theorem oneParamNormalizedFrameAdField_norm_le_dot {t : ℝ} {M : ℝ} (hM : 0≤M)
    (hBody : ‖oneParamNormalizedBodyInFrameDot A δ x F t‖≤M)
    (hBracket : ∀ i j,‖oneParamNormalizedBracketInFrameDot A δ x F i j‖≤M) :
    ‖oneParamNormalizedFrameAdFieldDot A δ x F t‖≤(m:ℝ)^2*M^2 := by
  have hB := oneParamFrameBilinearFromCoeffs_norm_le_dot
    (oneParamNormalizedBracketInFrameDot A δ x F) hM hBracket
  have hRank : (oneParamWordPointRankDot A δ x:ℝ)≤m := by
    exact_mod_cast oneParamFiniteSpanRank_le_fin_dot (oneParamWordBodyChartScaledColumnDot A δ x)
  have hRank2 : (oneParamWordPointRankDot A δ x:ℝ)^2≤(m:ℝ)^2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hRank _
  calc
    _ ≤ ‖oneParamNormalizedFrameBilinearDot A δ x F‖*
        ‖oneParamNormalizedBodyInFrameDot A δ x F t‖ :=
      (oneParamNormalizedFrameBilinearDot A δ x F).le_opNorm _
    _ ≤ (oneParamWordPointRankDot A δ x:ℝ)^2*M*M :=
      mul_le_mul hB hBody (norm_nonneg _) (mul_nonneg (sq_nonneg _) hM)
    _ ≤ (m:ℝ)^2*M*M :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hRank2 hM) hM
    _ = _ := by ring

end Frame

#check oneParamFrameBilinearFromCoeffsDot
#print axioms oneParamFrameBilinearFromCoeffsDot
#check oneParamFrameBilinearFromCoeffs_apply_dot
#print axioms oneParamFrameBilinearFromCoeffs_apply_dot
#check oneParamFrameBilinearFromCoeffs_norm_le_dot
#print axioms oneParamFrameBilinearFromCoeffs_norm_le_dot
#check oneParamFiniteSpanRank_le_fin_dot
#print axioms oneParamFiniteSpanRank_le_fin_dot
#check oneParamNormalizedFrameBilinearDot
#print axioms oneParamNormalizedFrameBilinearDot
#check oneParamNormalizedFrameReconstructDot
#print axioms oneParamNormalizedFrameReconstructDot
#check oneParamNormalizedFrameReconstruct_injective_dot
#print axioms oneParamNormalizedFrameReconstruct_injective_dot
#check oneParamNormalizedFrameBilinear_reconstruct_dot
#print axioms oneParamNormalizedFrameBilinear_reconstruct_dot
#check oneParamNormalizedFrameAdFieldDot
#print axioms oneParamNormalizedFrameAdFieldDot
#check oneParamNormalizedBodyInFrame_analytic_dot
#print axioms oneParamNormalizedBodyInFrame_analytic_dot
#check oneParamNormalizedFrameAdField_continuousOn_dot
#print axioms oneParamNormalizedFrameAdField_continuousOn_dot
#check oneParamNormalizedFrameAdField_intertwine_dot
#print axioms oneParamNormalizedFrameAdField_intertwine_dot
#check oneParamNormalizedFrameAdField_norm_le_dot
#print axioms oneParamNormalizedFrameAdField_norm_le_dot

end Wigner.Supplement51.Parametric
