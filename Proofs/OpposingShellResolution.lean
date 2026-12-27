module
public import OpposingShellPartition

@[expose] public section

noncomputable section
namespace Flandrin.OpposingShell
open Real Finset
open scoped ComplexConjugate InnerProductSpace
variable {ι κ τ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory ContinuousLinearMap
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
open Filter Topology
open Function
variable {S : ℤ → Set X}

namespace Partition
variable (h : Partition μ S)

theorem remainder_sq (s : Finset ℤ) (f : Space μ) :
    ‖(∑ i ∈ s, h.piece i f) - f‖^2 = ‖f‖^2 - ∑ i ∈ s, ‖h.piece i f‖^2 := by
  rw [eq_sub_iff_add_eq]
  simp only [space_sq]
  have hi (i : ℤ) (_ : i ∈ s) := space_integrable (h.piece i f)
  have he : ∀ᵐ x ∂μ, ∀ i, h.piece i f x = (S i).indicator (fun y => f y) x :=
    ae_all_iff.mpr fun i => h.piece_spec i f
  rw [← integral_finsetSum s hi,← integral_add
    (space_integrable ((∑ i ∈ s, h.piece i f) - f)) (integrable_finsetSum s hi)]
  apply integral_congr_ae
  filter_upwards [he,Lp.coeFn_sub (∑ i ∈ s, h.piece i f) f,
    Lp.coeFn_fun_finsetSum s (fun i => h.piece i f)] with x hx hu hv
  rw [hu,Pi.sub_apply,hv]
  simp only [hx]
  exact h.pointwise s x (fun y => f y)

theorem resolution (f : Space μ) : HasSum (fun i => h.piece i f) f := by
  have hn : Tendsto (fun s : Finset ℤ => ∑ i ∈ s, ‖h.piece i f‖^2) atTop (𝓝 (‖f‖^2)) :=
    h.square_sum f
  have ht : Tendsto (fun s : Finset ℤ => √(‖f‖^2 - ∑ i ∈ s, ‖h.piece i f‖^2))
      atTop (𝓝 (√(‖f‖^2 - ‖f‖^2))) := (tendsto_const_nhds.sub hn).sqrt
  change Tendsto (fun s : Finset ℤ => ∑ i ∈ s, h.piece i f) atTop (𝓝 f)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [← h.remainder_sq,Real.sqrt_sq (norm_nonneg _),sub_self,sqrt_zero] using ht

theorem schur {T : ℤ → Space μ →L[ℂ] Space μ} {C : ℝ} (hC : 0 ≤ C)
    (ht : ∀ q i f, ‖T q (h.piece i f)‖ ≤ C*decay (i-q)*‖h.piece i f‖) :
    Bessel T (C*cost) :=
  annular_schur h.bessel h.resolution hC ht

end Partition

end Flandrin.OpposingShell
