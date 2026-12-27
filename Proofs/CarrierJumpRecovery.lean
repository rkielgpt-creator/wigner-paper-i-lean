module
public import Mathlib.Analysis.Analytic.Uniqueness
public import CarrierJumpTrace

@[expose] public section

/-!
# From the lower branch to analytic recovery

Paper I, Lemma 3.3. A local reality hypothesis suffices. The difference
of the density and its conjugate has a support gap, so its transform is
holomorphic throughout the disk.
-/
noncomputable section
namespace Wigner.NegativeCorrection
open Filter Topology MeasureTheory Metric
open scoped Real ComplexConjugate

variable {h : ℝ → ℂ} {x₀ B ρ : ℝ} {L : ℂ → ℂ}
  (hm : Measurable h) (hb : ∀ y, ‖h y‖ ≤ B) (hi : Integrable h)
  (hρ : 0 < ρ) (hl : DifferentiableOn ℂ L (ball (x₀:ℂ) ρ))
  (hL : ∀ z ∈ ball (x₀:ℂ) ρ, z.im < 0 → L z = cauchyH h z)

private theorem real_in_disk {x : ℝ} (hx : |x-x₀| < ρ) :
    (x : ℂ) ∈ ball (x₀:ℂ) ρ := by
  rwa [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

private theorem re_of_disk {z : ℂ} (hz : z ∈ ball (x₀:ℂ) ρ) :
    |z.re - x₀| < ρ := by
  rw [mem_ball, dist_eq_norm] at hz
  simpa only [Complex.sub_re, Complex.ofReal_re] using
    (Complex.abs_re_le_norm (z - x₀)).trans_lt hz

include hm hb hi hl hL in
private theorem recover_trace {U : ℂ → ℂ}
    (hu : DifferentiableOn ℂ U (ball (x₀:ℂ) ρ))
    (hU : ∀ z ∈ ball (x₀:ℂ) ρ, 0 < z.im → U z = cauchyH h z)
    (x : ℝ) (hx : |x-x₀| < ρ) (ht : ContinuousAt h x) :
    (U x - L x) / (2 * Real.pi * Complex.I) = h x := by
  have hmem := real_in_disk hx
  have hnb := isOpen_ball.mem_nhds hmem
  exact cauchy_jump_trace hm hb hi ht (hu.continuousOn.continuousAt hnb)
    (hl.continuousOn.continuousAt hnb)
    (eventually_of_mem hnb hU) (eventually_of_mem hnb hL)

private theorem reflected_transform (h : ℝ → ℂ) (z : ℂ) :
    conj (cauchyH h (conj z)) = cauchyH (fun t => conj (h t)) z := by
  simp only [cauchyH, ← integral_conj, map_div₀, map_sub, Complex.conj_ofReal,
    Complex.conj_conj]

include hm hb hi in
theorem cauchy_recover_real (_hρ : 0 < ρ)
    (hl : DifferentiableOn ℂ L (ball (x₀:ℂ) ρ))
    (hL : ∀ z ∈ ball (x₀:ℂ) ρ, z.im < 0 → L z = cauchyH h z)
    (hr : ∀ x : ℝ, |x-x₀| < ρ → (h x).im = 0) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball (x₀:ℂ) ρ) ∧
      ∀ x : ℝ, |x-x₀| < ρ → ContinuousAt h x → H x = h x := by
  let b (t : ℝ) := conj (h t)
  let e (t : ℝ) := h t - b t
  have hbi : Integrable b := by
    apply hi.norm.mono' (Complex.continuous_conj.measurable.comp hm).aestronglyMeasurable
    exact ae_of_all _ fun y => (Complex.norm_conj _).le
  have hei : Integrable e := hi.sub hbi
  have he : DifferentiableOn ℂ (cauchyH e) (ball (x₀:ℂ) ρ) := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    apply cauchyH_holo_gap hei
    filter_upwards [(isOpen_lt (continuous_id.sub continuous_const).abs continuous_const).mem_nhds
      (re_of_disk hz)] with y hy
    exact sub_eq_zero.mpr (Complex.conj_eq_iff_im.mpr (hr y hy)).symm
  have hconj (z : ℂ) (hz : z ∈ ball (x₀:ℂ) ρ) : conj z ∈ ball (x₀:ℂ) ρ := by
    rw [mem_ball, dist_eq_norm] at *
    rwa [← Complex.conj_ofReal x₀, ← map_sub, Complex.norm_conj]
  let U (z : ℂ) := conj (L (conj z)) + cauchyH e z
  have hu : DifferentiableOn ℂ U (ball (x₀:ℂ) ρ) := by
    intro z hz
    have hd := hl.differentiableAt (isOpen_ball.mem_nhds (hconj z hz))
    exact (differentiableAt_conj_conj_iff.mpr hd).differentiableWithinAt.add (he z hz)
  have hU (z : ℂ) (hz : z ∈ ball (x₀:ℂ) ρ) (hpos : 0 < z.im) : U z = cauchyH h z := by
    unfold U
    rw [hL _ (hconj z hz) (by simpa using hpos), reflected_transform]
    have hsub : cauchyH e z = cauchyH h z - cauchyH b z := by
      unfold cauchyH e
      simp only [sub_div]
      exact integral_sub (cauchyH_integrable hi hpos.ne') (cauchyH_integrable hbi hpos.ne')
    rw [hsub]
    exact add_sub_cancel _ _
  exact ⟨fun z => (U z - L z) / (2 * Real.pi * Complex.I),
    (hu.sub hl).div_const _, recover_trace hm hb hi hl hL hu hU⟩

#print axioms cauchy_recover_real

private theorem both_sides {V : Set ℂ} (ho : IsOpen V) {x : ℝ} (hx : (x:ℂ) ∈ V) :
    (∃ z ∈ V, z.im < 0) ∧ (∃ z ∈ V, 0 < z.im) := by
  have hp : Tendsto (fun v : ℝ => (x:ℂ) + (v:ℂ) * Complex.I)
      (𝓝[>] 0) (𝓝 (x:ℂ)) := by
    have hc : Continuous (fun v : ℝ => (x:ℂ) + (v:ℂ) * Complex.I) := by fun_prop
    simpa using (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  have hn : Tendsto (fun v : ℝ => (x:ℂ) - (v:ℂ) * Complex.I)
      (𝓝[>] 0) (𝓝 (x:ℂ)) := by
    have hc : Continuous (fun v : ℝ => (x:ℂ) - (v:ℂ) * Complex.I) := by fun_prop
    simpa using (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  obtain ⟨v,hv,h₁,h₂⟩ := ((show ∀ᶠ v : ℝ in 𝓝[>] 0, 0 < v from self_mem_nhdsWithin).and
    ((hn.eventually (ho.mem_nhds hx)).and (hp.eventually (ho.mem_nhds hx)))).exists
  exact ⟨⟨_, h₁, by simpa using hv⟩, ⟨_, h₂, by simpa using hv⟩⟩

include hm hb hi hρ hl hL in
/-- With a one-sided gap, continue across the left half-disk and then
within the upper half-disk. The two traces now coincide. -/
theorem cauchy_recover_zero (hr : ∀ x : ℝ, |x-x₀| < ρ → x < x₀ → h x = 0) :
    ∀ x : ℝ, |x-x₀| < ρ → ContinuousAt h x → h x = 0 := by
  let V := ball (x₀:ℂ) ρ ∩ {z : ℂ | z.re < x₀}
  let U := ball (x₀:ℂ) ρ ∩ {z : ℂ | 0 < z.im}
  have ho : IsOpen V := isOpen_ball.inter (isOpen_lt Complex.continuous_re continuous_const)
  have hu : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
  have hc : Convex ℝ V := (convex_ball _ _).inter (convex_halfSpace_lt Complex.reLm.isLinear _)
  have hd : Convex ℝ U := (convex_ball _ _).inter (convex_halfSpace_gt Complex.imLm.isLinear 0)
  have hv : (↑(x₀-ρ/2) : ℂ) ∈ V := by
    refine ⟨real_in_disk ?_, show x₀-ρ/2 < x₀ by linarith⟩
    rw [abs_lt]
    constructor <;> linarith
  obtain ⟨⟨z,hz,hneg⟩,⟨w,hw,hpos⟩⟩ := both_sides ho hv
  have ha : DifferentiableOn ℂ (cauchyH h) V := by
    intro q hq
    apply DifferentiableAt.differentiableWithinAt
    apply cauchyH_holo_gap hi
    have hnb : {x : ℝ | |x-x₀| < ρ} ∈ 𝓝 q.re :=
      (isOpen_lt (continuous_id.sub continuous_const).abs continuous_const).mem_nhds
        (re_of_disk hq.1)
    filter_upwards [hnb, gt_mem_nhds (show q.re < x₀ from hq.2)] with t ht hl'
    exact hr t ht hl'
  have he : Set.EqOn L (cauchyH h) V := by
    refine ((hl.mono Set.inter_subset_left).analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
      (ha.analyticOnNhd ho) hc.isPreconnected hz ?_
    filter_upwards [ho.mem_nhds hz, Complex.continuous_im.continuousAt.tendsto.eventually_lt_const
      hneg] with t ht ht'
    exact hL t ht.1 ht'
  have ha' : DifferentiableOn ℂ (cauchyH h) U := fun t ht =>
    (cauchyH_holo hi (show 0 < t.im from ht.2).ne').differentiableWithinAt
  have he' : Set.EqOn L (cauchyH h) U :=
    ((hl.mono Set.inter_subset_left).analyticOnNhd hu).eqOn_of_preconnected_of_eventuallyEq
      (ha'.analyticOnNhd hu) hd.isPreconnected (show w ∈ U from ⟨hw.1,hpos⟩)
      (eventually_of_mem (ho.mem_nhds hw) fun _ ht => he ht)
  intro x hx ht
  have hh := recover_trace hm hb hi hl hL hl (fun _ hz hp => he' ⟨hz,hp⟩) x hx ht
  simpa only [sub_self, zero_div] using hh.symm

#print axioms cauchy_recover_zero
end Wigner.NegativeCorrection
