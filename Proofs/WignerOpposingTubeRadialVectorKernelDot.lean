module
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.CompactOpen
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

/-! Lift a true scalar radial kernel bound to a Hilbert-valued radial
input with the same constant. This avoids summing angular
multiplicities or assuming an abstract infinite tensor-product norm.
The projection proof uses only finite-dimensional coordinate sums
and compactness of the actual output's range. -/
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set
open scoped BigOperators ComplexInnerProductSpace ENNReal

variable {X Y H:Type*}
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The genuine integral, available as a continuous output function. -/
def radialVectorKernel (μ:Measure X) (K:C(X×Y,ℂ)) (f:C(X,H)):C(Y,H) :=
  let W:C(X×Y,H):=⟨fun z=>K z • f z.1,K.continuous.smul (f.continuous.comp continuous_fst)⟩
  ∫ x,W.curry x ∂μ

theorem radialVectorKernel_apply (μ:Measure X) [IsFiniteMeasure μ]
    (K:C(X×Y,ℂ)) (f:C(X,H)) (y:Y):
    radialVectorKernel μ K f y=∫ x,K (x,y) • f x ∂μ := by
  let W:C(X×Y,H):=⟨fun z=>K z • f z.1,K.continuous.smul (f.continuous.comp continuous_fst)⟩
  have hW:Integrable (fun x=>W.curry x) μ:=by
    simpa only [integrableOn_univ,Pi.pow_apply,Function.comp_apply] using
      W.curry.continuous.continuousOn.integrableOn_compact isCompact_univ
  unfold radialVectorKernel
  let L:C(Y,H) →L[ℂ] H:=ContinuousMap.evalCLM ℂ y
  have he:=L.integral_comp_comm hW
  simpa [W,L,ContinuousMap.evalCLM_apply] using he.symm

def radialScalarEstimate (μ:Measure X) (ν:Measure Y) (K:C(X×Y,ℂ)) (M:ℝ):Prop :=
  ∀ f:C(X,ℂ), (∫ y,‖radialVectorKernel μ K f y‖^2 ∂ν)≤M^2*(∫ x,‖f x‖^2 ∂μ)

theorem radial_projected_scalar_estimate (μ:Measure X) [IsFiniteMeasure μ]
    (ν:Measure Y) [IsFiniteMeasure ν] (K:C(X×Y,ℂ)) {M:ℝ} (hM:0≤M)
    (hScalar:radialScalarEstimate μ ν K M) (f:C(X,H))
    (V:Submodule ℂ H) [FiniteDimensional ℂ V]:
    (∫ y,‖V.orthogonalProjectionOnto (radialVectorKernel μ K f y)‖^2 ∂ν) ≤
      M^2*(∫ x,‖f x‖^2 ∂μ) := by
  classical
  let B:=stdOrthonormalBasis ℂ V
  let I:=Fin (Module.finrank ℂ V)
  let L:I→(H→L[ℂ]ℂ):=fun i=>(innerSL ℂ (B i)).comp V.orthogonalProjectionOnto
  let G:=radialVectorKernel μ K f
  let u:I→C(X,ℂ):=fun i=>⟨fun x=>L i (f x),(L i).continuous.comp f.continuous⟩
  have hnorm (v:H):‖V.orthogonalProjectionOnto v‖^2=∑ i:I,‖L i v‖^2:=by
    rw [←B.repr.norm_map (V.orthogonalProjectionOnto v),PiLp.norm_sq_eq_of_L2]
    apply Finset.sum_congr rfl
    intro i hi
    rw [B.repr_apply_apply]
    rfl
  have hcoords (i:I) (y:Y):L i (G y)=radialVectorKernel μ K (u i) y:=by
    rw [show G y=∫ x,K (x,y) • f x ∂μ from radialVectorKernel_apply μ K f y, radialVectorKernel_apply]
    have hfi:Integrable (fun x=>K (x,y) • f x) μ:=by
      apply (integrableOn_univ.mp ?_)
      exact (((K.continuous.comp (continuous_id.prodMk continuous_const)).smul
        f.continuous).continuousOn.integrableOn_compact isCompact_univ)
    rw [←(L i).integral_comp_comm hfi]
    apply integral_congr_ae
    filter_upwards with x
    rw [map_smul]
    rfl
  have hI (i:I):Integrable (fun y=>‖L i (G y)‖^2) ν:=by
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  have huI (i:I):Integrable (fun x=>‖u i x‖^2) μ:=by
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  have hfI:Integrable (fun x=>‖f x‖^2) μ:=by
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  have hV (x:X):‖V.orthogonalProjectionOnto (f x)‖^2≤‖f x‖^2:=
    pow_le_pow_left₀ (norm_nonneg _) (V.norm_orthogonalProjectionOnto_apply_le _) 2
  calc
    _ = ∑ i:I,∫ y,‖L i (G y)‖^2 ∂ν:=by
      simp_rw [hnorm]
      exact integral_finsetSum Finset.univ (fun i _=>hI i)
    _ = ∑ i:I,∫ y,‖radialVectorKernel μ K (u i) y‖^2 ∂ν:=by simp_rw [hcoords]
    _ ≤ ∑ i:I,M^2*(∫ x,‖u i x‖^2 ∂μ):=
      Finset.sum_le_sum (fun i _=>hScalar (u i))
    _ = M^2*(∫ x,‖V.orthogonalProjectionOnto (f x)‖^2 ∂μ):=by
      have he:(∫ x,‖V.orthogonalProjectionOnto (f x)‖^2 ∂μ)=
          ∑ i:I,∫ x,‖u i x‖^2 ∂μ:=by
        simp_rw [hnorm]
        exact integral_finsetSum Finset.univ (fun i _=>huI i)
      rw [he,Finset.mul_sum]
    _ ≤ M^2*(∫ x,‖f x‖^2 ∂μ):=by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg M)
      apply integral_mono _ hfI hV
      exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)

/-- Exact scalar-to-Hilbert estimate for genuine continuous compact
radial kernels, independent of angular dimension or multiplicity.
Finite-dimensional projections of the compact OUTPUT range suffice. -/
theorem radial_vector_scalar_estimate (μ:Measure X) [IsFiniteMeasure μ]
    (ν:Measure Y) [IsFiniteMeasure ν] (K:C(X×Y,ℂ)) {M:ℝ} (hM:0≤M)
    (hScalar:radialScalarEstimate μ ν K M) (f:C(X,H)):
    (∫ y,‖radialVectorKernel μ K f y‖^2 ∂ν)≤M^2*(∫ x,‖f x‖^2 ∂μ) := by
  classical
  let G:=radialVectorKernel μ K f
  have hG:IsCompact (Set.range G):=isCompact_range G.continuous
  refine le_of_forall_pos_le_add (fun ε hε=>?_ )
  let δ:=Real.sqrt (ε/(1+ν.real Set.univ))
  have hmass:0≤ν.real Set.univ:=by positivity
  have hδ:0<δ:=by dsimp [δ];positivity
  obtain ⟨T,hT,hfinite,hcover⟩:=hG.finite_cover_balls hδ
  let V:=Submodule.span ℂ T
  letI : FiniteDimensional ℂ V:=FiniteDimensional.span_of_finite ℂ hfinite
  have happrox (y:Y):‖G y-V.starProjection (G y)‖≤δ:=by
    have hy:=hcover (Set.mem_range_self y)
    obtain ⟨t,ht,hy⟩:=Set.mem_iUnion₂.mp hy
    have htv:t∈V:=Submodule.subset_span ht
    have hd:=Metric.infDist_le_dist_of_mem (x:=G y) htv
    rw [←V.dist_starProjection_eq_infDist (G y),dist_eq_norm,dist_eq_norm] at hd
    exact hd.trans (by simpa only [←dist_eq_norm] using le_of_lt (Metric.mem_ball.mp hy))
  have hp (y:Y):‖G y‖^2≤‖V.orthogonalProjectionOnto (G y)‖^2+δ^2:=by
    have he:=V.norm_sq_eq_add_norm_sq_starProjection (G y)
    rw [V.starProjection_orthogonal'] at he
    change ‖G y‖^2=‖V.orthogonalProjectionOnto (G y)‖^2+‖G y-V.starProjection (G y)‖^2 at he
    rw [he]
    exact add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) (happrox y) 2) _
  have hproj:=radial_projected_scalar_estimate μ ν K hM hScalar f V
  have hGint:Integrable (fun y=>‖G y‖^2) ν:=by
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  have hPint:Integrable (fun y=>‖V.orthogonalProjectionOnto (G y)‖^2) ν:=by
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  have hδsq:δ^2=ε/(1+ν.real Set.univ):=Real.sq_sqrt (by positivity)
  calc
    _ ≤ ∫ y,‖V.orthogonalProjectionOnto (G y)‖^2+δ^2 ∂ν:=
      integral_mono hGint (hPint.add (integrable_const _)) hp
    _ = (∫ y,‖V.orthogonalProjectionOnto (G y)‖^2 ∂ν)+ν.real Set.univ*δ^2:=by
      rw [integral_add hPint (integrable_const _),integral_const,smul_eq_mul]
    _ ≤ M^2*(∫ x,‖f x‖^2 ∂μ)+ε:=by
      apply add_le_add hproj
      rw [hδsq]
      rw [←mul_div_assoc]
      apply (div_le_iff₀ (by linarith)).mpr
      nlinarith only [hε]

#print axioms radialVectorKernel_apply
#print axioms radial_projected_scalar_estimate
#print axioms radial_vector_scalar_estimate
end Wigner.Opposing.Tube
