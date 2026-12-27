module
public import WignerOpposingTubeRadialVectorKernelDot
public import WignerOpposingTubeZonalFiniteDot

@[expose] public section

/-! The finite angular-harmonic radial block is bounded by the supremum
of its true scalar radial operator bounds. Every output of degree n
remains in the actual orthogonal range of P_n; there is no sum over
multiplicities. -/
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set
open scoped BigOperators ComplexInnerProductSpace

variable {X Y:Type*}
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y]

def radialAngularSlice (n:ℕ) (f:C(X,TubeAngularL2)):C(X,TubeAngularL2) :=
  ⟨fun x=>angularZonalProj n (f x),(angularZonalProj n).continuous.comp f.continuous⟩

def radialAngularBlock (μ:Measure X) (K:C(X×Y,ℂ)) (n:ℕ)
    (f:C(X,TubeAngularL2)):C(Y,TubeAngularL2) :=
  radialVectorKernel μ K (radialAngularSlice n f)

theorem radialAngularBlock_fixed (μ:Measure X) [IsFiniteMeasure μ]
    (K:C(X×Y,ℂ)) (n:ℕ) (f:C(X,TubeAngularL2)) (y:Y):
    angularZonalProj n (radialAngularBlock μ K n f y)=
      radialAngularBlock μ K n f y := by
  unfold radialAngularBlock
  rw [radialVectorKernel_apply]
  let F:=fun x=>K (x,y) • angularZonalProj n (f x)
  have hF:Integrable F μ:=by
    have hcont:Continuous F:=
      (K.continuous.comp (continuous_id.prodMk continuous_const)).smul
        ((angularZonalProj n).continuous.comp f.continuous)
    simpa only [integrableOn_univ] using hcont.continuousOn.integrableOn_compact isCompact_univ
  change angularZonalProj n (∫ x,F x ∂μ)=∫ x,F x ∂μ
  rw [←(angularZonalProj n).integral_comp_comm hF]
  apply integral_congr_ae
  filter_upwards with x
  unfold F
  rw [map_smul,angularZonalProj_idempotent]

theorem radialAngularBlock_pairwise_orthogonal (μ:Measure X) [IsFiniteMeasure μ]
    (K L:C(X×Y,ℂ)) {n m:ℕ} (hnm:n≠m) (f:C(X,TubeAngularL2)) (y:Y):
    inner ℂ (radialAngularBlock μ K n f y) (radialAngularBlock μ L m f y)=0 := by
  let u:=radialAngularBlock μ K n f y
  let v:=radialAngularBlock μ L m f y
  have hu:angularZonalProj n u=u:=radialAngularBlock_fixed μ K n f y
  have hv:angularZonalProj m v=v:=radialAngularBlock_fixed μ L m f y
  change inner ℂ u v=0
  rw [←hu,←hv]
  exact angularZonalProj_orthogonal hnm u v

def finiteRadialAngularBlock (μ:Measure X) (S:Finset ℕ)
    (K:ℕ→C(X×Y,ℂ)) (f:C(X,TubeAngularL2)):C(Y,TubeAngularL2) :=
  ∑ n∈S,radialAngularBlock μ (K n) n f

theorem finite_radial_angular_bound (μ:Measure X) [IsFiniteMeasure μ]
    (ν:Measure Y) [IsFiniteMeasure ν] (S:Finset ℕ)
    (K:ℕ→C(X×Y,ℂ)) {M:ℝ} (hM:0≤M)
    (hK:∀n∈S,radialScalarEstimate μ ν (K n) M)
    (f:C(X,TubeAngularL2)):
    (∫ y,‖finiteRadialAngularBlock μ S K f y‖^2 ∂ν)≤
      M^2*(∫ x,‖f x‖^2 ∂μ) := by
  classical
  let G (n:ℕ):=radialAngularBlock μ (K n) n f
  let U (n:ℕ):=radialAngularSlice n f
  have hG(n:ℕ):Integrable (fun y=>‖G n y‖^2) ν:=by
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  have hU(n:ℕ):Integrable (fun x=>‖U n x‖^2) μ:=by
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  have hF:Integrable (fun x=>‖f x‖^2) μ:=by
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  have hnorm(y:Y):‖finiteRadialAngularBlock μ S K f y‖^2=∑ n∈S,‖G n y‖^2:=by
    unfold finiteRadialAngularBlock
    simp only [ContinuousMap.sum_apply]
    exact angular_orthogonal_sum_sq (fun i _ j _ hij=>radialAngularBlock_pairwise_orthogonal μ (K i) (K j) hij f y)
  have hB(n:ℕ)(hn:n∈S):
      (∫ y,‖G n y‖^2 ∂ν)≤M^2*(∫ x,‖U n x‖^2 ∂μ):=
    radial_vector_scalar_estimate μ ν (K n) hM (hK n hn) (U n)
  calc
    _ = ∑ n∈S,∫ y,‖G n y‖^2 ∂ν:=by
      simp_rw [hnorm]
      exact integral_finsetSum S (fun n _=>hG n)
    _ ≤ ∑ n∈S,M^2*(∫ x,‖U n x‖^2 ∂μ):=
      Finset.sum_le_sum (fun n hn=>hB n hn)
    _ = M^2*(∫ x,∑ n∈S,‖U n x‖^2 ∂μ):=by
      rw [integral_finsetSum S (fun n _=>hU n),Finset.mul_sum]
    _ ≤ M^2*(∫ x,‖f x‖^2 ∂μ):=by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply integral_mono (integrable_finsetSum S (fun n _=>hU n)) hF
      intro x
      exact angularZonalProj_bessel S (f x)

#print axioms radialAngularBlock_fixed
#print axioms radialAngularBlock_pairwise_orthogonal
#print axioms finite_radial_angular_bound
end Wigner.Opposing.Tube
