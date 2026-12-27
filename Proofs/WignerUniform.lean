module
public import WignerCovariance
public import IntegratedMehler

@[expose] public section

/-!
# Uniform approximation of the physical Wigner transform on the whole plane
-/
noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Filter Topology
open scoped ComplexConjugate

theorem wignerLp_difference {h : ℝ} (hh : 0 < h) (f g u v : WaveSpace) (z : ℂ) :
    ‖wignerLp h f g z - wignerLp h u v z‖ ≤
      (π*h)⁻¹ * ‖f-u‖ * ‖g‖ + (π*h)⁻¹ * ‖u‖ * ‖g-v‖ := by
  have he : wignerLp h f g z - wignerLp h u v z =
      wignerLp h (f-u) g z + wignerLp h u (g-v) z := by
    simp only [wignerLp_inner, map_sub, inner_sub_right, inner_sub_left]
    ring
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (wignerLp_bound hh _ _ _) (wignerLp_bound hh _ _ _))

theorem wignerLp_uniform {ι : Type*} {l : Filter ι} {h : ℝ} (hh : 0 < h)
    {F G : ι → WaveSpace} {f g : WaveSpace}
    (hf : Tendsto F l (𝓝 f)) (hg : Tendsto G l (𝓝 g)) :
    TendstoUniformly (fun i => wignerLp h (F i) (G i)) (wignerLp h f g) l := by
  have h₁ : Tendsto (fun i => ‖f-F i‖) l (𝓝 0) :=
    by simpa using ((tendsto_const_nhds (x:=f)).sub hf).norm
  have h₂ : Tendsto (fun i => ‖g-G i‖) l (𝓝 0) :=
    by simpa using ((tendsto_const_nhds (x:=g)).sub hg).norm
  have ht : Tendsto (fun i => (π*h)⁻¹ * ‖f-F i‖ * ‖g‖ + (π*h)⁻¹ * ‖F i‖ * ‖g-G i‖) l
      (𝓝 0) := by
    simpa using ((h₁.const_mul ((π*h)⁻¹)).mul_const ‖g‖).add
      ((hf.norm.const_mul ((π*h)⁻¹)).mul h₂)
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with i hi
  intro z
  rw [dist_eq_norm]
  exact (wignerLp_difference hh _ _ _ _ z).trans_lt hi

theorem wignerLp_finite {h : ℝ} (hh : 0 < h) (a b : ℕ → ℂ) (S T : Finset ℕ) (z : ℂ) :
    wignerLp h (∑ i ∈ S, a i • hermiteLp hh i) (∑ j ∈ T, b j • hermiteLp hh j) z =
      ∑ i ∈ S, ∑ j ∈ T, a i * conj (b j) * cross h z i j := by
  rw [wignerLp_inner, inner_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum, sum_inner, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← wignerLp_inner, wignerLp_smul, wignerLp_basis hh]

def wignerPartial {h : ℝ} (hh : 0 < h) (f g : WaveSpace) (N : ℕ) (z : ℂ) : ℂ :=
  ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
    inner ℂ (hermiteLp hh i) f * conj (inner ℂ (hermiteLp hh j) g) * cross h z i j

theorem wignerPartial_uniform {h : ℝ} (hh : 0 < h) (f g : WaveSpace) :
    TendstoUniformly (wignerPartial hh f g) (wignerLp h f g) atTop := by
  have H := wignerLp_uniform hh (hermite_expansion hh f).tendsto_sum_nat
    (hermite_expansion hh g).tendsto_sum_nat
  have he (N : ℕ) : wignerPartial hh f g N = wignerLp h
      (∑ i ∈ Finset.range N, inner ℂ (hermiteLp hh i) f • hermiteLp hh i)
      (∑ j ∈ Finset.range N, inner ℂ (hermiteLp hh j) g • hermiteLp hh j) := by
    funext z
    rw [wignerLp_finite hh]
    rfl
  exact (funext he).symm ▸ H

theorem wignerLp_continuous {h : ℝ} (hh : 0 < h) (f g : WaveSpace) :
    Continuous (wignerLp h f g) := by
  apply (wignerPartial_uniform hh f g).continuous
  apply Eventually.frequently
  filter_upwards with N
  exact continuous_finsetSum _ (fun i _ => continuous_finsetSum _
    (fun j _ => continuous_const.mul (cross_continuous h i j)))

#print axioms wignerLp_uniform
#print axioms wignerLp_finite
#print axioms wignerPartial_uniform
#print axioms wignerLp_continuous
end Wigner.Fock
