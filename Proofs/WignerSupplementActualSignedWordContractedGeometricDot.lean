module
public import WignerSupplementActualSameFrameHalfGeometricDot
public import WignerSupplementActualEnlargedFrameReserveRadiusThreeDot

@[expose] public section

/-! True fine-scale contractions of signed atoms in one genuine
coarse frame. The actual adjoint coefficient series are composed
with the scale ratio; the actual right-body series acquire that
same ratio as a factor. Both keep a common geometric majorant.
The fixed physical dilation τ is applied separately to the actual
parameter space, so the common analytic collar covers its full
radius-three cube without altering the actual physical word. -/
noncomputable section
namespace Wigner.SupplementPV.AnalyticWordControlDot
open Set Filter
open scoped Topology ContDiff

variable {P Q E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem ordinaryTaylorCoeff_smul_actual_scale_dot (f : ℝ→E) (hf : AnalyticAt ℝ f 0)
    (a : ℝ) (n : ℕ) :
    ordinaryTaylorCoeffDot (fun t=>a • f (a*t)) n=a^(n+1) • ordinaryTaylorCoeffDot f n := by
  let L : E→L[ℝ] E := a • ContinuousLinearMap.id ℝ E
  have hs : AnalyticAt ℝ (fun t : ℝ=>a*t) 0 := analyticAt_const.mul analyticAt_id
  have hAt : AnalyticAt ℝ f (a*0) := by simpa only [mul_zero] using hf
  have hScaled : AnalyticAt ℝ (fun t=>f (a*t)) 0 := hAt.comp hs
  change ordinaryTaylorCoeffDot (fun t => L (f (a*t))) n=_
  rw [ordinaryTaylorCoeff_clm_comp_dot L _ n hScaled.contDiffAt,
    ordinaryTaylorCoeff_actual_scale_dot f hf a n]
  change a • (a^n • ordinaryTaylorCoeffDot f n)=_
  rw [smul_smul,pow_succ,mul_comm a]

/-- Actual contracted one-variable coefficient fields retain the
same uniform geometric majorant. The extra body factor is optional,
and no parameter derivative of the selected frame or scale occurs. -/
theorem paperUniformTaylorGeomBound_contractedFamily_dot (f : P→ℝ→E)
    (select : Q→P) (a : Q→ℝ) (ha : ∀ p,|a p|≤1)
    (hf : ∀ p,AnalyticAt ℝ (f p) 0) (hGeom : paperUniformTaylorGeomBoundDot f) :
    paperUniformTaylorGeomBoundDot (fun p t=>f (select p) (a p*t)) ∧
    paperUniformTaylorGeomBoundDot (fun p t=>a p • f (select p) (a p*t)) := by
  obtain ⟨C,K,hC,hK,hB⟩ := hGeom
  have hPow (p : Q) (n : ℕ) : |a p|^n≤1 := by
    simpa only [pow_zero] using pow_right_anti₀ (abs_nonneg (a p)) (ha p) (Nat.zero_le n)
  constructor
  · refine ⟨C,K,hC,hK,?_⟩
    intro p n
    rw [ordinaryTaylorCoeff_actual_scale_dot _ (hf _) (a p) n,norm_smul,Real.norm_eq_abs,abs_pow]
    calc
      _ ≤ 1*‖ordinaryTaylorCoeffDot (f (select p)) n‖ :=
        mul_le_mul_of_nonneg_right (hPow p n) (norm_nonneg _)
      _ ≤ C*K^n := by rw [one_mul]; exact hB (select p) n
  · refine ⟨C,K,hC,hK,?_⟩
    intro p n
    rw [ordinaryTaylorCoeff_smul_actual_scale_dot _ (hf _) (a p) n,norm_smul,Real.norm_eq_abs,abs_pow]
    calc
      _ ≤ 1*‖ordinaryTaylorCoeffDot (f (select p)) n‖ :=
        mul_le_mul_of_nonneg_right (hPow p (n+1)) (norm_nonneg _)
      _ ≤ C*K^n := by rw [one_mul]; exact hB (select p) n

#print axioms ordinaryTaylorCoeff_smul_actual_scale_dot
#print axioms paperUniformTaylorGeomBound_contractedFamily_dot
end Wigner.SupplementPV.AnalyticWordControlDot

namespace Flandrin.Graph
open Wigner.SupplementPV.AnalyticWordControlDot Matrix Set Filter
open scoped Matrix.Norms.Operator ContDiff Topology
attribute [local instance 2000] LieRing.ofAssociativeRing
attribute [local instance 2000] LieAlgebra.ofAssociativeAlgebra

/-- True right-log velocity of the precomposed physical atom.
The ratio appears as an actual derivative, not an assumed
coefficient-array scaling rule. -/
theorem paperMatrixRightBody_scaled_parameter_dot {d : ℕ} (Z : ℝ→Mat d) (a t : ℝ)
    (hZ : DifferentiableAt ℝ Z (a*t)) :
    paperMatrixRightBodyDot (fun u=>Z (a*u)) t=a • paperMatrixRightBodyDot Z (a*t) := by
  have hInner : HasDerivAt (fun u : ℝ=>a*u) a t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul a
  have h : HasDerivAt (fun u=>Z (a*u)) (a • deriv Z (a*t)) t := hZ.hasDerivAt.scomp t hInner
  simp only [paperMatrixRightBodyDot,h.deriv,smul_mul_assoc]

/-- Exact actual contracted letter family: genuine local invertible
matrix curves, actual right bodies and opposite conjugations in the
same selected Lie space, and both uniform analytic coefficient
majorants. All rates may vary with the parameters and sign/letter
choices; only |a|≤1 is necessary. -/
theorem paperActualSignedWordContracted_uniformGeom_dot {d n : ℕ} {P Q : Type*}
    (G : LieSubalgebra ℝ (Mat d)) (b : P→Module.Basis (Fin n) ℝ G) (q : Mat d→ₗ[ℝ] G)
    (Z : P→ℝ→Mat d) (T : ℝ) (hT : 0<T)
    (hLocal : ∀ p t,t∈Ioo (-T) T→AnalyticAt ℝ (Z p) t ∧ IsUnit (Z p t))
    (hBody : ∀ p t,t∈Ioo (-T) T→paperMatrixRightBodyDot (Z p) t∈G)
    (hPres : ∀ p t,t∈Ioo (-T) T→∀ w∈G,Z p t*w*(Z p t)⁻¹∈G)
    (hAdj : paperUniformTaylorGeomBoundDot (fun p t=>paperActualBasisRightAdjointDot G (b p) q (Z p t)))
    (hVel : paperUniformTaylorGeomBoundDot (fun p t=>paperBasisAmbientCoordinateDot G (b p) q
      (paperMatrixRightBodyDot (Z p) t)))
    (sel : Q→P) (a : Q→ℝ) (ha : ∀ p,|a p|≤1) :
    let F := fun p t=>Z (sel p) (a p*t)
    (∀ p t,t∈Ioo (-T) T→AnalyticAt ℝ (F p) t ∧ IsUnit (F p t) ∧
      paperMatrixRightBodyDot (F p) t∈G ∧ ∀ w∈G,F p t*w*(F p t)⁻¹∈G) ∧
    paperUniformTaylorGeomBoundDot (fun p t=>paperActualBasisRightAdjointDot G (b (sel p)) q (F p t)) ∧
    paperUniformTaylorGeomBoundDot (fun p t=>paperBasisAmbientCoordinateDot G (b (sel p)) q
      (paperMatrixRightBodyDot (F p) t)) := by
  dsimp only
  let A := fun p t=>paperActualBasisRightAdjointDot G (b p) q (Z p t)
  let w := fun p t=>paperBasisAmbientCoordinateDot G (b p) q (paperMatrixRightBodyDot (Z p) t)
  have h₀ : (0:ℝ)∈Ioo (-T) T := by constructor <;> linarith
  have hAa (p : P) : AnalyticAt ℝ (A p) 0 :=
    (paperActualRightFields_analyticAt_dot G (b p) q (Z p) 0 (hLocal p 0 h₀).1 (hLocal p 0 h₀).2).2
  have hwa (p : P) : AnalyticAt ℝ (w p) 0 :=
    (paperActualRightFields_analyticAt_dot G (b p) q (Z p) 0 (hLocal p 0 h₀).1 (hLocal p 0 h₀).2).1
  have hArg (p : Q) (t : ℝ) (ht : t∈Ioo (-T) T) : a p*t∈Ioo (-T) T := by
    apply abs_lt.mp
    rw [abs_mul]
    calc
      _ ≤ 1*|t| := mul_le_mul_of_nonneg_right (ha p) (abs_nonneg t)
      _ < T := by rw [one_mul]; exact abs_lt.mpr ht
  have hW (p : Q) (t : ℝ) (ht : t∈Ioo (-T) T) :
      paperMatrixRightBodyDot (fun s=>Z (sel p) (a p*s)) t =
        a p • paperMatrixRightBodyDot (Z (sel p)) (a p*t) :=
    paperMatrixRightBody_scaled_parameter_dot (Z (sel p)) (a p) t
      (hLocal (sel p) _ (hArg p t ht)).1.differentiableAt
  refine ⟨?_,(paperUniformTaylorGeomBound_contractedFamily_dot A sel a ha hAa hAdj).1,?_⟩
  · intro p t ht
    obtain ⟨hZa,hZu⟩ := hLocal (sel p) (a p*t) (hArg p t ht)
    have hInner : AnalyticAt ℝ (fun s : ℝ=>a p*s) t := analyticAt_const.mul analyticAt_id
    exact ⟨hZa.comp hInner,hZu,by rw [hW p t ht]; exact G.smul_mem _ (hBody (sel p) _ (hArg p t ht)),
      hPres (sel p) _ (hArg p t ht)⟩
  · obtain ⟨C,K,hC,hK,hB⟩ := (paperUniformTaylorGeomBound_contractedFamily_dot w sel a ha hwa hVel).2
    refine ⟨C,K,hC,hK,?_⟩
    intro p n'
    have hEq : (fun t=>paperBasisAmbientCoordinateDot G (b (sel p)) q
        (paperMatrixRightBodyDot (fun s=>Z (sel p) (a p*s)) t))=ᶠ[𝓝 0]
        (fun t=>a p • w (sel p) (a p*t)) := by
      filter_upwards [isOpen_Ioo.mem_nhds h₀] with t ht
      rw [hW p t ht,map_smul]
    rw [ordinaryTaylorCoeff_congr_dot hEq]
    exact hB p n'

#print axioms paperMatrixRightBody_scaled_parameter_dot
#print axioms paperActualSignedWordContracted_uniformGeom_dot
end Flandrin.Graph
