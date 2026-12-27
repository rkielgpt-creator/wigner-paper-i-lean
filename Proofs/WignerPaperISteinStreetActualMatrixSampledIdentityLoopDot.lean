module

public import WignerPaperISteinStreetActualSampledCommonIdentityLoopDot
public import WignerSupplementActualPureTaylorSampleDataDot

@[expose] public section
noncomputable section

namespace Flandrin.Graph
open Wigner.SupplementPV.AnalyticWordControlDot WignerPaperISteinStreet Set Matrix
open scoped Matrix.Norms.Operator Matrix
attribute [local instance 2000] LieRing.ofAssociativeRing
attribute [local instance 2000] LieAlgebra.ofAssociativeAlgebra

/-- True sample units of the actual pure curves, not independent
formal invertible matrices. The sampled coordinate adjoint is the
conjugation by the sampled inverse unit, and the sampled radial body
is exactly the ordinary derivative of the literal identity loop. -/
theorem paperActualPureSampledIdentityLoopGram_dot {d m N : ℕ}
    (G : LieSubalgebra ℝ (Mat d)) (b : Module.Basis (Fin m) ℝ G)
    (q : Mat d →ₗ[ℝ] G) (hq : ∀ z : G,q (z:Mat d)=z)
    (Z : Bool → ℝ → Mat d) (r h : ℝ)
    (hh : 0<h) (hhr : h*((N+1 : ℕ):ℝ)≤r)
    (hLocal : ∀ i : Bool, ∀ t : ℝ, |t|≤r →
      AnalyticAt ℝ (Z i) t ∧ IsUnit (Z i t) ∧ paperMatrixLeftBodyDot (Z i) t∈G)
    (hPres : ∀ i : Bool, ∀ t : ℝ, |t|≤r →
      ∀ x∈G, paperMatrixAdjointDot (Z i) t x∈G) :
    let s := fun j : AxisSampleIndexDot Bool N => h*(j.2.val:ℝ)
    let p := actualAxisSampleArrayDot (N:=N)
      (fun i => paperActualBasisAdjointDot G b q (Z i))
      (fun i => paperActualBasisRadialDot G b q (Z i)) h
    ∃ U : AxisSampleIndexDot Bool N → (Mat d)ˣ,
      (∀ j, (U j:Mat d)=Z j.1 (s j)) ∧
      let W := sampledCommonIdentityLoopWordDot (d:=m) U U (fun j => Z j.1) s
      W 0=1 ∧ DifferentiableAt ℝ W 0 ∧
        (∀ j : SampledOrbitColumnIndexDot m (AxisSampleIndexDot Bool N) (AxisSampleIndexDot Bool N),
          paperBasisAmbientCoordinateDot G b q
            (fderiv ℝ W 0 (Pi.single j (1:ℝ) :
              SampledOrbitColumnIndexDot m (AxisSampleIndexDot Bool N) (AxisSampleIndexDot Bool N)→ℝ)) =
            sampledOrbitColumnDot p j) ∧
        let M : Matrix (Fin m)
          (SampledOrbitColumnIndexDot m (AxisSampleIndexDot Bool N) (AxisSampleIndexDot Bool N)) ℝ :=
          Matrix.of (fun i j => paperBasisAmbientCoordinateDot G b q
            (fderiv ℝ W 0 (Pi.single j (1:ℝ) :
              SampledOrbitColumnIndexDot m (AxisSampleIndexDot Bool N) (AxisSampleIndexDot Bool N)→ℝ)) i)
        (M*Mᴴ).det = sampledOrbitGramDetDot p := by
  classical
  dsimp only
  let s := fun j : AxisSampleIndexDot Bool N => h*(j.2.val:ℝ)
  let p := actualAxisSampleArrayDot (N:=N)
      (fun i => paperActualBasisAdjointDot G b q (Z i))
      (fun i => paperActualBasisRadialDot G b q (Z i)) h
  have hTime (j : AxisSampleIndexDot Bool N) : |s j|≤r := by
    have h0 : 0≤s j := by dsimp [s]; positivity
    have hj : (j.2.val:ℝ)≤((N+1 : ℕ):ℝ) := by exact_mod_cast (Nat.le_of_lt j.2.isLt)
    rw [abs_of_nonneg h0]
    exact (mul_le_mul_of_nonneg_left hj hh.le).trans hhr
  let U (j : AxisSampleIndexDot Bool N) := (hLocal j.1 (s j) (hTime j)).2.1.unit
  have hU (j : AxisSampleIndexDot Bool N) : (U j:Mat d)=Z j.1 (s j) :=
    (hLocal j.1 (s j) (hTime j)).2.1.unit_spec
  have hInv (j : AxisSampleIndexDot Bool N) : (↑((U j)⁻¹):Mat d)=(Z j.1 (s j))⁻¹ := by
    rw [←hU j,Matrix.nonsing_inv_eq_ringInverse,Ring.inverse_unit]
  let C := paperBasisAmbientCoordinateDot G b q
  let H := G.toSubmodule
  let df := fun j : AxisSampleIndexDot Bool N => deriv (Z j.1) (s j)
  have hD (j : AxisSampleIndexDot Bool N) : HasDerivAt (Z j.1) (df j) (s j) :=
    (hLocal j.1 (s j) (hTime j)).1.differentiableAt.hasDerivAt
  have hConj (j : AxisSampleIndexDot Bool N) (x : Mat d) :
      sampledUnitConjugateDot (U j)⁻¹ x=paperMatrixAdjointDot (Z j.1) (s j) x := by
    rw [sampledUnitConjugateDot,inv_inv,hInv,hU,paperMatrixAdjoint_apply_dot]
  have hP (j : AxisSampleIndexDot Bool N) (x : Mat d) (hx : x∈H) :
      sampledUnitConjugateDot (U j)⁻¹ x∈H := by
    rw [hConj]
    exact hPres j.1 (s j) (hTime j) x hx
  have hCoord (j : AxisSampleIndexDot Bool N) (x : Mat d) (hx : x∈H) :
      C (sampledUnitConjugateDot (U j)⁻¹ x)=p.1 j (C x) := by
    rw [hConj]
    change C (paperMatrixAdjointDot (Z j.1) (s j) x) =
      paperActualBasisAdjointDot G b q (Z j.1) (s j) (C x)
    rw [paperActualBasisAdjointDot,paperBasisAdjointTransport_apply_dot,
      paperBasisEmbedding_coordinate_mem_dot G b q hq x hx]
  have hRad (j : AxisSampleIndexDot Bool N) :
      (↑((U j)⁻¹):Mat d)*(s j•df j)=paperMatrixRadialBodyDot (Z j.1) (s j) := by
    rw [hInv,mul_smul_comm]
    rfl
  have hBody (j : AxisSampleIndexDot Bool N) : (↑((U j)⁻¹):Mat d)*(s j•df j)∈H := by
    rw [hRad]
    change s j • paperMatrixLeftBodyDot (Z j.1) (s j) ∈ G
    exact G.smul_mem _ (hLocal j.1 (s j) (hTime j)).2.2
  have hBodyCoord (j : AxisSampleIndexDot Bool N) : C ((↑((U j)⁻¹):Mat d)*(s j•df j))=p.2 j := by
    rw [hRad]
    rfl
  obtain ⟨hZero,hDiff,hCols⟩ := sampled_common_identity_loop_coordinate_columns_dot p
    U U (fun j : AxisSampleIndexDot Bool N => Z j.1) s df C H
    (fun j => (hU j).symm) hD hP hCoord hBody hBodyCoord
  exact ⟨U,hU,hZero,hDiff,hCols,
    sampled_common_identity_loop_gram_eq_dot p U U (fun j : AxisSampleIndexDot Bool N => Z j.1) s C hCols⟩

#print axioms paperActualPureSampledIdentityLoopGram_dot

end Flandrin.Graph
