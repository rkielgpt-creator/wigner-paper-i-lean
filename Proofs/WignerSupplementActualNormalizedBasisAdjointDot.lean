module
public import WignerSupplementActualSameFrameUniformRealizationDot
public import Mathlib.Analysis.Normed.Operator.Bilinear

@[expose] public section

/-! True adjoint of an actual matrix curve in a genuine finite
basis of its generated Lie algebra. The normalized ordinary
adjoint equation is an exact derivative identity, not a formal
recurrence or approximation. Its zero-order bound is obtained
from the actual normalized exponential word on the common
coordinate ball, not from an ambient inverse-frame norm. -/
noncomputable section
namespace Wigner.SupplementPV.AnalyticWordControlDot
open Set Flandrin.Graph
open scoped BigOperators ContDiff

def paperNormalizedBracketCLMDot {m : ℕ}
    (K : Fin m → (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) :
    (Fin m → ℝ) →L[ℝ] ((Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight (K i)

theorem paperNormalizedBracketCLM_apply_dot {m : ℕ}
    (K : Fin m → (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) (a v : Fin m → ℝ) :
    paperNormalizedBracketCLMDot K a v = ∑ i, a i • K i v := by
  simp [paperNormalizedBracketCLMDot]

theorem paperNormalizedBracketCLM_norm_le_dot {m : ℕ}
    (K : Fin m → (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) (D : ℝ) (hD : 0≤D)
    (hK : ∀ i, ‖K i‖≤D) :
    ‖paperNormalizedBracketCLMDot K‖≤(m:ℝ)*D := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro a
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [paperNormalizedBracketCLM_apply_dot]
  calc
    _ ≤ ∑ i : Fin m, ‖a i • K i v‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin m, ‖a‖*D*‖v‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      calc
        ‖a i‖*‖K i v‖ ≤ ‖a i‖*(D*‖v‖) :=
          mul_le_mul_of_nonneg_left
            ((K i).le_opNorm v |>.trans (mul_le_mul_of_nonneg_right (hK i) (norm_nonneg _)))
            (norm_nonneg _)
        _ ≤ ‖a‖*(D*‖v‖) :=
          mul_le_mul_of_nonneg_right (norm_le_pi_norm a i) (mul_nonneg hD (norm_nonneg _))
        _ = ‖a‖*D*‖v‖ := by ring
    _ = (m*D)*‖a‖*‖v‖ := by simp [nsmul_eq_mul]; ring

/-- Compact uniform norm bound for the true normalized adjoint
word. The parameter is the finite bounded array K and actual
coordinates c in one compact ball. -/
theorem paperNormalizedAdjointWord_uniform_norm_dot {m : ℕ}
    (D a : ℝ) (hD : 0≤D) (_ha : 0≤a) :
    ∃ M : ℝ, 0≤M ∧ ∀ K : Fin m → (Fin m → ℝ) →L[ℝ] (Fin m → ℝ),
      (∀ i, ‖K i‖≤D) → ∀ c : Fin m → ℝ, ‖c‖≤a →
        ‖paperNormalizedAdjointWordDot K c (List.finRange m)‖≤M := by
  let F := Fin m → ℝ
  let Q := Fin m → F →L[ℝ] F
  let T : Set (Q × F) := Metric.closedBall 0 D ×ˢ Metric.closedBall 0 a
  have hT : IsCompact T := (isCompact_closedBall (0:Q) D).prod (isCompact_closedBall (0:F) a)
  let A := fun p : Q × F => paperNormalizedAdjointWordDot p.1 p.2 (List.finRange m)
  have hAc : Continuous A := continuous_iff_continuousAt.mpr fun p => by
    exact (paperNormalizedAdjointWord_joint_analytic_dot
      (fun i => ContinuousLinearMap.proj i) (List.finRange m) p).continuousAt
  obtain ⟨M,hM⟩ := (hT.image hAc).isBounded.exists_norm_le
  refine ⟨max 0 M,le_max_left _ _,?_⟩
  intro K hK c hc
  have hKm : K ∈ Metric.closedBall (0:Q) D := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg hD).mpr hK
  have hcm : c ∈ Metric.closedBall (0:F) a := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hc
  exact (hM (A (K,c)) ⟨(K,c),⟨hKm,hcm⟩,rfl⟩).trans (le_max_right _ _)

#print axioms paperNormalizedBracketCLM_apply_dot
#print axioms paperNormalizedBracketCLM_norm_le_dot
#print axioms paperNormalizedAdjointWord_uniform_norm_dot
end Wigner.SupplementPV.AnalyticWordControlDot

namespace Flandrin.Graph
open Wigner.SupplementPV.AnalyticWordControlDot Matrix Set NormedSpace
open scoped Matrix.Norms.Operator BigOperators Topology ContDiff
attribute [local instance 2000] LieRing.ofAssociativeRing
attribute [local instance 2000] LieAlgebra.ofAssociativeAlgebra

variable {d m : ℕ} (G : LieSubalgebra ℝ (Mat d)) (b : Module.Basis (Fin m) ℝ G)
    (q : Mat d →ₗ[ℝ] G) (hq : ∀ v : G,q (v:Mat d)=v)

include hq in
theorem paperBasisCoordinate_embedding_dot (a : Fin m → ℝ) :
    paperBasisAmbientCoordinateDot G b q (paperBasisAmbientEmbeddingDot G b a)=a := by
  rw [paperBasisAmbientCoordinate_apply_dot,paperBasisAmbientEmbedding_apply_dot,hq,
    LinearEquiv.apply_symm_apply]

include hq in
/-- Exact intertwining of the commutator by any actual Lie
algebra vector, not only a selected generator. -/
theorem paperBasisCoordinate_arbitrary_ad_intertwines_dot (z v : Mat d) (hz : z∈G) (hv : v∈G) :
    paperBasisAmbientCoordinateDot G b q (paperMatrixAdDot d z v) =
      paperNormalizedBracketCLMDot (paperBasisAdOperatorDot b)
        (paperBasisAmbientCoordinateDot G b q z) (paperBasisAmbientCoordinateDot G b q v) := by
  let C := paperBasisAmbientCoordinateDot G b q
  let w : G := ⟨z,hz⟩
  have hqz : q z=w := hq w
  have hrep : z=∑ i : Fin m, C z i • (b i:Mat d) := by
    have h := b.equivFun_symm_apply (b.equivFun w)
    have he := congrArg G.toSubmodule.subtype h
    simpa only [LinearEquiv.symm_apply_apply,map_sum,map_smul,Submodule.subtype_apply,
      C,paperBasisAmbientCoordinate_apply_dot,hqz] using he
  calc
    C (paperMatrixAdDot d z v) =
        C (paperMatrixAdDot d (∑ i : Fin m,C z i • (b i:Mat d)) v) := by
          exact congrArg (fun u => C (paperMatrixAdDot d u v)) hrep
    _ = ∑ i : Fin m,C z i • C (paperMatrixAdDot d (b i:Mat d) v) := by
      simp
    _ = ∑ i : Fin m,C z i • paperBasisAdOperatorDot b i (C v) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [paperMatrixAd_apply_dot,paperBasisCoordinate_ad_intertwines_dot G b q hq i v hv]
    _ = _ := (paperNormalizedBracketCLM_apply_dot (paperBasisAdOperatorDot b) (C z) (C v)).symm

def paperTransportEnd {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (C : E →L[ℝ] F) (B : F →L[ℝ] E) :
    paperNormedEndDot E →L[ℝ] paperNormedEndDot F :=
  (ContinuousLinearMap.compL ℝ F E F C).comp
    ((ContinuousLinearMap.compL ℝ F E E).flip B)

/-- Actual continuous linear transport on ambient endomorphisms. -/
def paperBasisAdjointTransportCLMDot :
    paperNormedEndDot (Mat d) →L[ℝ] ((Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) :=
  paperTransportEnd (E:=Mat d) (paperBasisAmbientCoordinateDot G b q)
    (paperBasisAmbientEmbeddingDot G b)

@[simp] theorem paperBasisAdjointTransport_apply_dot (L : paperNormedEndDot (Mat d)) (a : Fin m → ℝ) :
    paperBasisAdjointTransportCLMDot G b q L a =
      paperBasisAmbientCoordinateDot G b q (L (paperBasisAmbientEmbeddingDot G b a)) := rfl

def paperActualBasisAdjointDot (Z : ℝ → Mat d) (t : ℝ) :
    (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
  paperBasisAdjointTransportCLMDot G b q (paperMatrixAdjointDot Z t)

theorem paperMatrixAdjoint_analyticAt_unit_dot (Z : ℝ → Mat d) (t : ℝ)
    (hZ : AnalyticAt ℝ Z t) (hu : IsUnit (Z t)) :
    AnalyticAt ℝ (paperMatrixAdjointDot Z) t := by
  have hi : AnalyticAt ℝ Ring.inverse (Z t) := by
    simpa only [IsUnit.unit_spec] using (analyticAt_inverse (𝕜:=ℝ) hu.unit)
  have hInv : AnalyticAt ℝ (fun x => (Z x)⁻¹) t := by
    simpa only [Function.comp_def,Matrix.nonsing_inv_eq_ringInverse] using! hi.comp hZ
  exact (ContinuousLinearMap.mulLeftRight ℝ (Mat d)).analyticAt_bilinear _ |>.comp₂ hInv hZ

theorem paperActualBasisAdjoint_analyticAt_unit_dot (Z : ℝ → Mat d) (t : ℝ)
    (hZ : AnalyticAt ℝ Z t) (hu : IsUnit (Z t)) :
    AnalyticAt ℝ (paperActualBasisAdjointDot G b q Z) t :=
  ((paperBasisAdjointTransportCLMDot G b q).analyticAt _).comp
    (paperMatrixAdjoint_analyticAt_unit_dot Z t hZ hu)

include hq in
theorem paperActualBasisAdjoint_zero_dot (Z : ℝ → Mat d) (hZ₀ : Z 0=1) :
    paperActualBasisAdjointDot G b q Z 0=1 := by
  ext a i
  rw [paperActualBasisAdjointDot,paperMatrixAdjoint_zero_dot hZ₀]
  exact congrFun (paperBasisCoordinate_embedding_dot G b q hq a) i

include hq in
/-- Actual ordinary normalized adjoint equation on the common
chart where the true adjoint preserves the actual Lie subspace. -/
theorem paperActualBasisAdjoint_deriv_dot (Z : ℝ → Mat d) (t : ℝ)
    (hZ : AnalyticAt ℝ Z t) (hu : IsUnit (Z t))
    (hD : paperMatrixLeftBodyDot Z t∈G)
    (hAd : ∀ v∈G, paperMatrixAdjointDot Z t v∈G) :
    deriv (paperActualBasisAdjointDot G b q Z) t =
      -(paperNormalizedBracketCLMDot (paperBasisAdOperatorDot b)
        (paperBasisAmbientCoordinateDot G b q (paperMatrixLeftBodyDot Z t)) *
          paperActualBasisAdjointDot G b q Z t) := by
  have hA := paperMatrixAdjoint_analyticAt_unit_dot Z t hZ hu
  have h := ((paperBasisAdjointTransportCLMDot G b q).hasFDerivAt.comp_hasDerivAt t
    hA.differentiableAt.hasDerivAt).deriv
  change deriv (paperActualBasisAdjointDot G b q Z) t =
      paperBasisAdjointTransportCLMDot G b q (deriv (paperMatrixAdjointDot Z) t) at h
  rw [h,paperMatrixAdjoint_deriv_dot Z hZ.differentiableAt hu,map_neg]
  congr 1
  ext a i
  change paperBasisAmbientCoordinateDot G b q (paperMatrixAdDot d (paperMatrixLeftBodyDot Z t)
    (paperMatrixAdjointDot Z t (paperBasisAmbientEmbeddingDot G b a))) i = _
  have hm : paperBasisAmbientEmbeddingDot G b a∈G :=
    (b.equivFun.symm a).property
  rw [paperBasisCoordinate_arbitrary_ad_intertwines_dot G b q hq _ _
    hD (hAd _ hm)]
  rfl

include hq in
/-- Actual normalized adjoint equals the normalized exponential
word on the actual coordinate chart. This simultaneously proves
the needed preservation of G. -/
theorem paperActualBasisAdjoint_eq_word_dot (Z : ℝ → Mat d) (t : ℝ) (c : Fin m → ℝ)
    (he : Z t=paperBasisExpProductDot (List.finRange m) (fun i => (b i:Mat d)) c) :
    paperActualBasisAdjointDot G b q Z t =
      paperNormalizedAdjointWordDot (paperBasisAdOperatorDot b) c (List.finRange m) ∧
      (∀ v∈G,paperMatrixAdjointDot Z t v∈G) := by
  constructor
  · ext a i
    simp only [paperActualBasisAdjointDot,paperBasisAdjointTransport_apply_dot,paperMatrixAdjoint_apply_dot,he]
    have hm : paperBasisAmbientEmbeddingDot G b a∈G :=
      (b.equivFun.symm a).property
    rw [paperNormalizedAdjointWord_eq_actual_dot G (paperBasisAmbientCoordinateDot G b q)
      (List.finRange m) (fun i => (b i:Mat d)) (paperBasisAdOperatorDot b) c
      (fun i _ => (b i).property)
      (fun i _ v hv => paperBasisCoordinate_ad_intertwines_dot G b q hq i v hv)
      _ hm,paperBasisCoordinate_embedding_dot G b q hq]
  · intro v hv
    rw [paperMatrixAdjoint_apply_dot,he]
    exact paperBasisExpProduct_conj_mem_dot G (List.finRange m) (fun i => (b i:Mat d)) c
      (fun i _ => (b i).property) v hv

#print axioms paperBasisCoordinate_embedding_dot
#print axioms paperBasisCoordinate_arbitrary_ad_intertwines_dot
#print axioms paperBasisAdjointTransport_apply_dot
#print axioms paperMatrixAdjoint_analyticAt_unit_dot
#print axioms paperActualBasisAdjoint_analyticAt_unit_dot
#print axioms paperActualBasisAdjoint_zero_dot
#print axioms paperActualBasisAdjoint_deriv_dot
#print axioms paperActualBasisAdjoint_eq_word_dot
end Flandrin.Graph
