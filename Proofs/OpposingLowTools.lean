module
public import OpposingTemporalLocalLemma
public import WignerOpposingTubeLowGaussianDot

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

variable {ι E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem compact_control (ι : Type) {S : Set E} {f : E → F} (hs : IsCompact S)
    (hf : ∀ x ∈ S, ContDiffAt ℝ ∞ f x) :
    Control S (fun _ : ι => f) := by
  refine ⟨fun _ => hf,fun n => ?_⟩
  have hd : ContinuousOn (iteratedFDeriv ℝ n f) S := fun x hx =>
    ((hf x hx).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn hd
  exact ⟨|C|,abs_nonneg _,fun _ x hx => (hC x hx).trans (le_abs_self _)⟩

theorem constant_compact (S : Set E) {K : Set F} (hk : IsCompact K) {f : ι → F}
    (hf : ∀ i, f i ∈ K) : Control S (fun i _ => f i) := by
  obtain ⟨A,hA⟩ := hk.exists_bound_of_continuousOn (continuous_id.continuousOn)
  exact Control.const S (abs_nonneg A) (fun i => (hA _ (hf i)).trans (le_abs_self _))

theorem pair {S : Set E} {f : ι → E → F} {g : ι → E → G}
    (h : Control S f) (k : Control S g) :
    Control S (fun i x => (f i x,g i x)) := by
  have h' := (h.linear (ContinuousLinearMap.inl ℝ F G)).add
    (k.linear (ContinuousLinearMap.inr ℝ F G))
  simpa only [ContinuousLinearMap.inl_apply,ContinuousLinearMap.inr_apply,
    Prod.mk_add_mk,add_zero,zero_add] using h'

theorem sections {S : Set E} {K : Set F} (hs : IsCompact S) (hk : IsCompact K)
    {f : F × E → G} (hf : ∀ x ∈ K ×ˢ S, ContDiffAt ℝ ∞ f x)
    {v : ι → F} (hv : ∀ i, v i ∈ K) :
    Control S (fun i x => f (v i,x)) :=
  (compact_control ι (hk.prod hs) hf).comp
    (pair (constant_compact S hk hv) (Control.fixed ι hs contDiff_id)) (fun i _ hx => ⟨hv i,hx⟩)

theorem tube {D : Set (Plane × ℝ)} (hD : IsOpen D)
    (hbase : ∀ z ∈ Icc (1/4:ℝ) 3, ((0:Plane),z) ∈ D) :
    ∃ δ : ℝ, 0 < δ ∧ Metric.closedBall (0:Plane) δ ×ˢ Icc (1/4:ℝ) 3 ⊆ D := by
  obtain ⟨U,V,hU,_,h0,hV,hUV⟩ := generalized_tube_lemma
    (isCompact_singleton (x:=(0:Plane))) (isCompact_Icc (a:=(1/4:ℝ)) (b:=3)) hD
    (fun x hx => by change (x.1,x.2) ∈ D; rw [mem_singleton_iff.mp hx.1]; exact hbase x.2 hx.2)
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (h0 (mem_singleton _)))
  refine ⟨δ/2,half_pos hδ,fun x hx => hUV ⟨hb (Metric.mem_ball.mpr ?_),hV hx.2⟩⟩
  exact lt_of_le_of_lt (Metric.mem_closedBall.mp hx.1) (half_lt_self hδ)

def times := Icc (1/4:ℝ) 3
def disk (δ : ℝ) := Metric.closedBall (0:Plane) δ

theorem disk_mem {q γ δ : ℝ} (hq : 0 ≤ q) (hd : q ≤ δ) (hg : |γ| ≤ δ) :
    (q,γ) ∈ disk δ := by
  rw [disk,Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
  exact max_le (by simpa [Real.norm_eq_abs,abs_of_nonneg hq] using hd) (by simpa using hg)

theorem disk_compact (δ : ℝ) : IsCompact (disk δ) := isCompact_closedBall _ _

theorem times_pos {z : ℝ} (hz : z ∈ times) : 0 < z := by linarith only [hz.1]

theorem seconds {f : BandPoint → ℝ} {p : Plane} {z : ℝ}
    (h : ∀ᶠ t in 𝓝 z, ContDiffAt ℝ ∞ f (p,t)) :
    deriv (deriv (fun t => f (p,t))) z = bandDz (bandDz f) (p,z) := by
  have hd {g : BandPoint → ℝ} {x : ℝ} (hg : ContDiffAt ℝ ∞ g (p,x)) :
      HasDerivAt (fun t => g (p,t)) (bandDz g (p,x)) x :=
    (hg.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_const x p).prodMk (hasDerivAt_id x))
  have he : deriv (fun t => f (p,t)) =ᶠ[𝓝 z] (fun t => bandDz f (p,t)) :=
    h.mono fun t ht => (hd ht).deriv
  exact he.deriv_eq.trans (hd ((h.self_of_nhds.fderiv_right (by simp)).clm_apply
    contDiffAt_const)).deriv

end Flandrin.OpposingTemporal.Stationary.Low
