module
public import GenericPhysicalBaire
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Topology.Baire.CompleteMetrizable

@[expose] public section

/-! The complete ambient spaces of Section 8. The norm is taken on the open
strip even when continuity up to the two boundary lines is required. -/
noncomputable section
namespace Wigner.Oval.StripProfile
open Real Set Filter Topology

/-- Drop both of the strict inequalities, retaining the optional linear constraints. -/
structure Ambient (s : ℝ) (symm boundary : Prop) where
  F : ℂ → ℂ
  bounded : ∃ M : ℝ, ∀ z : ℂ, |z.im| < s → ‖F z‖ ≤ M
  periodic : ∀ z : ℂ, |z.im| < s → F (z + 2*π) = F z
  holomorphic : DifferentiableOn ℂ F {z : ℂ | |z.im| < s}
  real_on_real : ∀ t : ℝ, (F t).im = 0
  half : symm → ∀ t : ℝ, F (t + (π:ℂ)) = F t
  extend : boundary → ContinuousOn F {z : ℂ | |z.im| ≤ s}

namespace Ambient
variable {s : ℝ} {symm boundary : Prop}

def restriction (P : Ambient s symm boundary) :
    BoundedContinuousFunction {z : ℂ // |z.im| < s} ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z => P.F z)
    P.holomorphic.continuousOn.domRestrict P.bounded.choose
    (fun z => P.bounded.choose_spec z z.property)

instance : PseudoMetricSpace (Ambient s symm boundary) :=
  PseudoMetricSpace.induced restriction inferInstance

theorem dist_apply (P Q : Ambient s symm boundary) (z : ℂ) (hz : |z.im| < s) :
    dist (P.F z) (Q.F z) ≤ dist P Q :=
  BoundedContinuousFunction.dist_coe_le_dist (f := P.restriction) (g := Q.restriction) ⟨z,hz⟩

/-- Radial approach to the boundary transfers the identical bound on differences. -/
theorem dist_apply_closed (P Q : Ambient s symm boundary) (hs : 0 < s) (hb : boundary)
    (z : ℂ) (hz : |z.im| ≤ s) : dist (P.F z) (Q.F z) ≤ dist P Q := by
  let u := fun r : ℝ => (r : ℂ) * z
  have h₁ : Tendsto u (𝓝[<] 1) (𝓝 z) := by
    have hc : Continuous u := by unfold u; fun_prop
    simpa [u] using (hc.continuousWithinAt (s := Iio 1) (x := 1)).tendsto
  have h₂ : ∀ᶠ r in 𝓝[<] (1 : ℝ), |(u r).im| < s := by
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 from zero_lt_one)] with r hr
    simp only [u, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, abs_mul, abs_of_pos hr.1]
    exact (mul_le_mul_of_nonneg_left hz hr.1.le).trans_lt (mul_lt_of_lt_one_left hs hr.2)
  have h₃ : Tendsto u (𝓝[<] 1) (𝓝[{w : ℂ | |w.im| ≤ s}] z) :=
    tendsto_nhdsWithin_iff.mpr ⟨h₁,h₂.mono fun _ h => h.le⟩
  apply le_of_tendsto (((P.extend hb z hz).tendsto.comp h₃).dist
    ((Q.extend hb z hz).tendsto.comp h₃))
  exact h₂.mono fun r hr => P.dist_apply Q (u r) hr

/-- Pointwise limits of Cauchy sequences converge uniformly on each of the
required domains. Outside them the chosen representatives are immaterial. -/
private theorem uniform_limit {P : ℕ → Ambient s symm boundary}
    (hP : CauchySeq P) {U : Set ℂ}
    (hU : ∀ m n : ℕ, ∀ z ∈ U, dist ((P m).F z) ((P n).F z) ≤ dist (P m) (P n)) :
    TendstoUniformlyOn (fun n => (P n).F)
      (fun z => limUnder atTop (fun n => (P n).F z)) atTop U := by
  have hc : UniformCauchySeqOn (fun n => (P n).F) atTop U := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hP ε hε
    exact ⟨N, fun m hm n hn z hz => (hU m n z hz).trans_lt (hN m hm n hn)⟩
  exact hc.tendstoUniformlyOn_of_tendsto fun _ hz => (hc.cauchySeq hz).tendsto_limUnder

theorem complete (symm boundary : Prop) (hs : 0 < s) :
    CompleteSpace (Ambient s symm boundary) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro P hP
  let G := fun z => limUnder atTop (fun n => (P n).F z)
  have hu : TendstoUniformlyOn (fun n => (P n).F) G atTop {z : ℂ | |z.im| < s} :=
    uniform_limit hP fun m n => (P m).dist_apply (P n)
  have hg : DifferentiableOn ℂ G {z : ℂ | |z.im| < s} :=
    hu.tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun n => (P n).holomorphic)
      (isOpen_lt Complex.continuous_im.abs continuous_const)
  have hbound : ∃ M : ℝ, ∀ z : ℂ, |z.im| < s → ‖G z‖ ≤ M := by
    obtain ⟨n,hn⟩ := (Metric.tendstoUniformlyOn_iff.mp hu 1 zero_lt_one).exists
    obtain ⟨M,hM⟩ := (P n).bounded
    exact ⟨1+M,fun z hz => (norm_le_norm_sub_add (G z) ((P n).F z)).trans
      (add_le_add (by simpa [dist_eq_norm] using (hn z hz).le) (hM z hz))⟩
  have hper : ∀ z : ℂ, |z.im| < s → G (z + 2*π) = G z := by
    intro z hz
    have h : |(z + 2*π).im| < s := by simpa using hz
    exact tendsto_nhds_unique_of_eventuallyEq (hu.tendsto_at h) (hu.tendsto_at hz)
      (Eventually.of_forall fun n => (P n).periodic z hz)
  have hr : ∀ t : ℝ, (G t).im = 0 := by
    intro t
    have h : |(t:ℂ).im| < s := by simpa using hs
    exact tendsto_nhds_unique_of_eventuallyEq
      (Complex.continuous_im.continuousAt.tendsto.comp (hu.tendsto_at h)) tendsto_const_nhds
      (Eventually.of_forall fun n => (P n).real_on_real t)
  have hh : symm → ∀ t : ℝ, G (t + (π:ℂ)) = G t := by
    intro h t
    have hi : |(t:ℂ).im| < s := by simpa using hs
    have hj : |((t:ℂ) + (π:ℂ)).im| < s := by simpa using hs
    exact tendsto_nhds_unique_of_eventuallyEq (hu.tendsto_at hj) (hu.tendsto_at hi)
      (Eventually.of_forall fun n => (P n).half h t)
  have he : boundary → ContinuousOn G {z : ℂ | |z.im| ≤ s} := by
    intro hb
    have hc : TendstoUniformlyOn (fun n => (P n).F) G atTop {z : ℂ | |z.im| ≤ s} :=
      uniform_limit hP fun m n => (P m).dist_apply_closed (P n) hs hb
    exact hc.continuousOn (Eventually.of_forall fun n => (P n).extend hb).frequently
  let Q : Ambient s symm boundary := ⟨G,hbound,hper,hg,hr,hh,he⟩
  refine ⟨Q,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu (ε / 2) (half_pos hε)] with n hn
  rw [dist_comm]
  change dist Q.restriction (P n).restriction < ε
  exact lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (half_pos hε).le).mpr
    fun z => (hn z z.property).le) (half_lt_self hε)

end Ambient
end Wigner.Oval.StripProfile
