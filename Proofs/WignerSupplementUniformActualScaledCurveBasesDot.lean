module
public import WignerSupplementUniformStandardNormalizedCoordinatesDot

@[expose] public section

/-! Actual standard-coordinate uniform realization of scaled
matrix curves in a family of genuine bases of ONE actual Lie
subalgebra. The actual basis commutator bounds and actual
normalized ordinary left velocities are the only quantitative
inputs. The true normalized chart law and Picard receiver
already proved from them provide a common parameter interval.
No ambient frame condition number or full ambient rank. -/
noncomputable section
namespace Flandrin.Graph
open Wigner.SupplementPV.AnalyticWordControlDot Matrix Filter Set NormedSpace Metric
open scoped Matrix.Norms.Operator Topology NNReal ContDiff
attribute [local instance 2000] LieRing.ofAssociativeRing
attribute [local instance 2000] LieAlgebra.ofAssociativeAlgebra

theorem paperMatrixLeftBody_analyticAt_unit_dot {d : ℕ} (Z : ℝ → Mat d) (t : ℝ)
    (hZ : AnalyticAt ℝ Z t) (hu : IsUnit (Z t)) :
    AnalyticAt ℝ (paperMatrixLeftBodyDot Z) t := by
  have hi : AnalyticAt ℝ Ring.inverse (Z t) := by
    simpa only [IsUnit.unit_spec] using (analyticAt_inverse (𝕜:=ℝ) hu.unit)
  have hInv : AnalyticAt ℝ (fun x => (Z x)⁻¹) t := by
    simpa only [Function.comp_def,Matrix.nonsing_inv_eq_ringInverse] using! hi.comp hZ
  exact hInv.mul hZ.deriv

/-- Literal true scaled curves in actual bases, simultaneously
over an arbitrary parameter family. The frame may vary without
any continuity hypothesis on its selection; compactness is
only applied to the bounded normalized adjoint arrays. -/
theorem paperUniformScaledMatrixCurveInBases_realization_dot {d m : ℕ} {Θ : Type*}
    (G : LieSubalgebra ℝ (Mat d)) (b : Θ → Module.Basis (Fin m) ℝ G)
    (q : Mat d →ₗ[ℝ] G) (hq : ∀ x : G,q (x:Mat d)=x)
    (C : ℝ) (hC : 0≤C)
    (hbr : ∀ θ i j l, |(b θ).equivFun ⁅b θ i,b θ j⁆ l|≤C)
    (Z : Θ → ℝ → Mat d) («λs» : Θ → ℝ) (hZ₀ : ∀ θ,Z θ 0=1)
    (T : ℝ) (hT : 0<T) (V : ℝ≥0)
    (hLocal : ∀ θ, ∀ t∈Icc (-T) T,
      AnalyticAt ℝ (Z θ) («λs» θ*t) ∧ IsUnit (Z θ («λs» θ*t)) ∧
        paperMatrixLeftBodyDot (Z θ) («λs» θ*t) ∈ G)
    (hVel : ∀ θ, ∀ t∈Icc (-T) T,
      ‖paperBasisAmbientCoordinateDot G (b θ) q
        («λs» θ • paperMatrixLeftBodyDot (Z θ) («λs» θ*t))‖≤V) :
    ∃ a : ℝ≥0, 0<a ∧ ∃ ε : ℝ, 0<ε ∧ ε≤T ∧ ∃ M : ℝ≥0,
      ∀ θ, ∃ c : ℝ → (Fin m → ℝ), c 0=0 ∧
        ∀ t∈Ioo (-ε) ε,
          c t∈closedBall 0 a ∧ ‖deriv c t‖≤M ∧
          Z θ («λs» θ*t) =
            paperBasisExpProductDot (List.finRange m) (fun i => (b θ i:Mat d)) (c t) := by
  let K := fun θ => paperBasisAdOperatorDot (b θ)
  let C' := (m:ℝ)*C
  have hC' : 0≤C' := by dsimp [C']; positivity
  have hK (θ : Θ) (i : Fin m) : ‖K θ i‖≤C' :=
    by simpa only [K,C',Fintype.card_fin] using paperBasisAdOperator_norm_le_dot (b θ) C hC (hbr θ) i
  let Φ := fun θ a => paperBasisExpProductDot (List.finRange m) (fun i => (b θ i:Mat d)) a
  let emb := fun θ => paperBasisAmbientEmbeddingDot G (b θ)
  let Z' := fun θ t => Z θ («λs» θ*t)
  let D := fun θ t => «λs» θ • paperMatrixLeftBodyDot (Z θ) («λs» θ*t)
  let ξ := fun θ t => paperBasisAmbientCoordinateDot G (b θ) q (D θ t)
  have hDmem (θ : Θ) (t : ℝ) (ht : t∈Icc (-T) T) : D θ t∈G :=
    G.smul_mem _ (hLocal θ t ht).2.2
  have hDa (θ : Θ) (t : ℝ) (ht : t∈Icc (-T) T) : AnalyticAt ℝ (D θ) t := by
    have h := paperMatrixLeftBody_analyticAt_unit_dot (Z θ) («λs» θ*t)
      (hLocal θ t ht).1 (hLocal θ t ht).2.1
    have hScale : AnalyticAt ℝ (fun x : ℝ => «λs» θ*x) t := analyticAt_const.mul analyticAt_id
    exact (show AnalyticAt ℝ (fun _ : ℝ => «λs» θ) t from analyticAt_const).smul (h.comp hScale)
  have hDCont (θ : Θ) : ContinuousOn (D θ) (Icc (-T) T) :=
    fun t ht => (hDa θ t ht).continuousAt.continuousWithinAt
  have hξCont (θ : Θ) : ContinuousOn (ξ θ) (Icc (-T) T) :=
    (paperBasisAmbientCoordinateDot G (b θ) q).continuous.comp_continuousOn (hDCont θ)
  have hΦdiff (θ : Θ) (a : Fin m → ℝ) : DifferentiableAt ℝ (Φ θ) a :=
    (paperBasisExpProduct_analytic_dot (List.finRange m) (fun i => (b θ i:Mat d))
      (fun i u => u i) a (fun i _ => (ContinuousLinearMap.proj i : (Fin m → ℝ) →L[ℝ] ℝ).analyticAt a)).differentiableAt
  have hΦlaw (θ : Θ) (c v : Fin m → ℝ) :
      fderiv ℝ (Φ θ) c v =
        Φ θ c*emb θ (paperStandardNormalizedChartJacDot (K θ) c v) :=
    paperActualBasisChart_fderiv_standardNormalized_dot G (b θ) q hq c v
  have hDRec (θ : Θ) (t : ℝ) (ht : t∈Ioo (-T) T) : D θ t=emb θ (ξ θ t) :=
    (paperBasisEmbedding_coordinate_mem_dot G (b θ) q hq (D θ t)
      (hDmem θ t (Ioo_subset_Icc_self ht))).symm
  have hZ (θ : Θ) (t : ℝ) (ht : t∈Ioo (-T) T) : HasDerivAt (Z' θ) (Z' θ t*D θ t) t := by
    have hLoc := hLocal θ t (Ioo_subset_Icc_self ht)
    have hin : HasDerivAt (fun x : ℝ => «λs» θ*x) («λs» θ) t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul («λs» θ)
    have h := hLoc.1.differentiableAt.hasDerivAt.scomp t hin
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hLoc.2.1
    have he : Z' θ t*D θ t = «λs» θ • deriv (Z θ) («λs» θ*t) := by
      dsimp only [Z',D,paperMatrixLeftBodyDot]
      rw [mul_smul_comm,←mul_assoc,Matrix.mul_nonsing_inv _ hdet,Matrix.one_mul]
    rw [he]
    exact h
  have h₀ (θ : Θ) : Z' θ 0=Φ θ 0 := by
    dsimp only [Z',Φ]
    rw [mul_zero,hZ₀]
    exact (paperBasisExpProduct_zero_dot (List.finRange m) (fun i => (b θ i:Mat d))).symm
  exact paperUniformStandardNormalizedCoordinateRealization_dot K C' hC' hK Φ emb Z' D ξ
    T hT V hξCont hVel hΦdiff hΦlaw hDRec hDCont hZ h₀

#print axioms paperMatrixLeftBody_analyticAt_unit_dot
#print axioms paperUniformScaledMatrixCurveInBases_realization_dot
end Flandrin.Graph
