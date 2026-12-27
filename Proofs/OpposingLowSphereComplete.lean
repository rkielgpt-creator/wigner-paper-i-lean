module
public import OpposingLowSphereDense

@[expose] public section

/-! Completeness of the spherical projections via their polynomial
expansions and uniform convergence of the exponential series. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Wigner.Opposing.Tube Filter
open scoped InnerProductSpace Topology

def sphereColumn (x : TubeSphere) : Kernel TubeSphere →L[ℂ] TubeAngularL2 :=
  sphereLp.comp (ContinuousMap.compCLM ℂ ℂ ⟨fun y => (x,y), by fun_prop⟩)

theorem sphereColumn_zonal (n : ℕ) (x : TubeSphere) :
    sphereColumn x (angularZonalKernel n) = angularZonalColumn n x := rfl

theorem sphereColumn_exponential (v : TubeE4) :
    ∃ (x : TubeSphere) (w : ℂ),
      sphereLp (sphereExponential v) = sphereColumn x (angularExponentialKernel w) := by
  obtain ⟨x,t,h⟩ : ∃ (x : TubeSphere) (t : ℝ), v = t • (x:TubeE4) := by
    by_cases hv : v = 0
    · exact ⟨tubePole,0,by simp [hv]⟩
    have hn := norm_pos_iff.mpr hv
    refine ⟨⟨‖v‖⁻¹ • v,?_⟩,‖v‖,?_⟩
    · rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
    · exact (smul_inv_smul₀ hn.ne' v).symm
  refine ⟨x,(t:ℂ),?_⟩
  apply congrArg sphereLp
  ext y
  change (Real.exp ⟪v,(y:TubeE4)⟫_ℝ : ℂ) =
    Complex.exp ((t:ℂ)*(⟪(x:TubeE4),(y:TubeE4)⟫_ℝ:ℂ))
  rw [h,real_inner_smul_left,Complex.ofReal_exp,Complex.ofReal_mul]

theorem harmonicSpace_dense :
    (⨆ n, harmonicSpace n).topologicalClosure = ⊤ := by
  let S := (⨆ n, harmonicSpace n).topologicalClosure
  have hc : IsClosed (S : Set TubeAngularL2) := Submodule.isClosed_topologicalClosure _
  have hp (x : TubeSphere) (p : Polynomial ℂ) : sphereColumn x (angularPolynomialKernel p) ∈ S := by
    rw [angularPolynomialKernel_expansion,map_sum]
    refine Submodule.sum_mem _ fun n _ => ?_
    rw [map_smul,sphereColumn_zonal]
    apply Submodule.smul_mem
    exact Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem n
      ((harmonicSpace_mem n _).mpr (angularZonalColumn_fixed n x)))
  have he (v : TubeE4) : sphereLp (sphereExponential v) ∈ S := by
    obtain ⟨x,w,h⟩ := sphereColumn_exponential v
    rw [h]
    exact hc.mem_of_tendsto ((sphereColumn x).continuous.continuousAt.tendsto.comp
      (angularExponentialTaylor_tendsto w)) (Eventually.of_forall (fun _ => hp x _))
  apply top_unique
  rw [← sphereExponential_lp_dense]
  refine Submodule.topologicalClosure_minimal _ ?_ hc
  exact Submodule.span_le.mpr (by rintro _ ⟨v,rfl⟩; exact he v)

end Flandrin.OpposingTemporal.Stationary.Low
