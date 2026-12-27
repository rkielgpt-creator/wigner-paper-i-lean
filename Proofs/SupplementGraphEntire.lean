module
public import SupplementGraphGenerator
public import PacketReflection
public import WignerSupplementLadderGraphDot
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

/-! # Holomorphic dependence of the physical coherent packets

The Cauchy integral of the continuous Hilbert-space curve has the same
coordinates as the curve itself. This gives strong derivatives in the
physical norm directly from the explicit Bargmann monomials.
-/
noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric
open scoped Real Topology ComplexInnerProductSpace

variable {d : ℕ}

theorem coord_circle (k : Fin d → ℕ) {g : ℂ → PhysicalH d} {c : ℂ}
    (hg : CircleIntegrable g c 1) :
    coordB k (∮ z in C(c,1), g z) = ∮ z in C(c,1), coordB k (g z) := by
  unfold circleIntegral
  erw [←(coordB k).intervalIntegral_comp_comm hg.out]
  simp only [map_smul]

theorem entire_of_coord (f : ℂ → PhysicalH d) (hf : Continuous f)
    (hd : ∀ k, Differentiable ℂ (fun z => coordB k (f z))) : Differentiable ℂ f := by
  intro c
  have hi : CircleIntegrable f c 1 := hf.continuousOn.circleIntegrable zero_le_one
  have he : f =ᶠ[𝓝 c] fun w => (2*(π:ℂ)*I)⁻¹ • ∮ z in C(c,1), (z-w)⁻¹ • f z := by
    filter_upwards [ball_mem_nhds c zero_lt_one] with w hw
    have hg : CircleIntegrable (fun z => (z-w)⁻¹ • f z) c 1 := by
      have hn (z : ℂ) (hz : z ∈ sphere c 1) : z-w ≠ 0 := by
        apply sub_ne_zero.mpr
        intro heq
        rw [heq] at hz
        exact (mem_ball.mp hw).ne (mem_sphere.mp hz)
      exact (((continuousOn_id.sub continuousOn_const).inv₀ hn).smul hf.continuousOn).circleIntegrable
        zero_le_one
    apply (bargmann d).injective
    ext k
    change coordB k (f w) =
      coordB k ((2*(π:ℂ)*I)⁻¹ • ∮ z in C(c,1), (z-w)⁻¹ • f z)
    rw [map_smul,coord_circle k hg]
    simp_rw [map_smul]
    exact ((hd k).differentiableOn.diffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hw).symm
  have hn : c ∉ sphere c |(1:ℝ)| := by simp
  exact ((Complex.hasDerivAt_circleIntegral_sub_inv_smul hi hn).differentiableAt.const_smul
    ((2*(π:ℂ)*I)⁻¹)).congr_of_eventuallyEq he

theorem entire_packet {u : ℂ → Fin d → ℂ} (hu : Differentiable ℂ u) :
    Differentiable ℂ (fun z => packetLp (u z)) := by
  refine entire_of_coord _ ((packetLp_continuous d).comp hu.continuous) ?_
  intro k
  simp_rw [coordB_apply,bargmann_packet]
  change Differentiable ℂ (fun z => (Real.sqrt (gramMass d) : ℂ) * gammaCoeff (u z) k)
  unfold gammaCoeff
  fun_prop

#print axioms entire_packet
end Flandrin.Graph
