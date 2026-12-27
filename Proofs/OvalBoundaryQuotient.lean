module
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FunProp

@[expose] public section

/-! A two-stage maximum modulus argument for inverting a radial boundary trace.
The displacement of a boundary pole only uses continuity of the trace. -/
noncomputable section
namespace Wigner.Oval.BoundaryQuotient
open Set Filter Topology NormedSpace

/-- The open annular domain. The values of `q` off the unit circle are immaterial. -/
def shell (q : ℂ → ℝ) (R : ℝ) : Set ℂ :=
  {w | R < ‖w‖ ∧ ‖w‖ < q (NormedSpace.normalize w)}

/-- A holomorphic map with radial boundary values and a quantified error on both
components of the frontier. -/
structure Data (q : ℂ → ℝ) (R B d : ℝ) (Z : ℂ → ℂ) : Prop where
  pos : 0 < R
  nonneg : 0 ≤ B
  gap : R + 3 * B < d
  continuous : ContinuousOn q {u | ‖u‖ = 1}
  range : ∀ u, ‖u‖ = 1 → 1/2 < q u ∧ q u ≤ 1 ∧ d < q u
  regular : DiffContOnCl ℂ Z (shell q R)
  trace : ∀ u, ‖u‖ = 1 → Z (q u • u) = u
  bound : ∀ w ∈ frontier (shell q R), ‖Z w - w‖ ≤ B

variable {q : ℂ → ℝ} {R B d : ℝ} {Z : ℂ → ℂ} {u t v w : ℂ} {p r : ℝ}

/-- Exact squared-distance comparison between radial points and their errors. -/
theorem outer_identity (ht : ‖t‖ = 1) (hu : ‖u‖ = 1) (r p : ℝ) :
    ‖r • t - p • u‖ ^ 2 - ‖(1 - r) • t - (1 - p) • u‖ ^ 2 =
      (r + p - 1) * ‖t - u‖ ^ 2 := by
  simp only [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, ht, hu]
  ring

private theorem unit_smul (hu : ‖u‖ = 1) (hr : 0 < r) : ‖r • u‖ = r := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hu, mul_one]

private theorem unit_circle_preconnected : IsPreconnected {u : ℂ | ‖u‖ = 1} := by
  have h : {u : ℂ | ‖u‖ = 1} = Metric.sphere (0 : ℂ) 1 := by
    ext u
    simp
  rw [h, ← Complex.range_exp_mul_I]
  exact isPreconnected_range (by fun_prop)

namespace Data
variable (H : Data q R B d Z)
include H

theorem inner_lt (hu : ‖u‖ = 1) : R < q u := by
  linarith [H.nonneg, H.gap, (H.range u hu).2.2]

private theorem radial_continuous (hw : 0 < ‖w‖) :
    ContinuousAt (fun z : ℂ => q (NormedSpace.normalize z)) w := by
  have h : ContinuousOn (fun z : ℂ => NormedSpace.normalize z) {z | 0 < ‖z‖} :=
    (continuous_norm.continuousOn.inv₀ fun z hz => (show 0 < ‖z‖ from hz).ne').smul
      continuousOn_id
  exact (H.continuous.comp h fun z hz => norm_normalize (norm_pos_iff.mp hz)).continuousAt
    ((isOpen_lt continuous_const continuous_norm).mem_nhds hw)

theorem isOpen_shell : IsOpen (shell q R) := by
  apply isOpen_iff_mem_nhds.mpr
  intro w hw
  exact inter_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hw.1 :
    {z : ℂ | R < ‖z‖} ∈ 𝓝 w)
      (continuous_norm.continuousAt.eventually_lt (H.radial_continuous (H.pos.trans hw.1)) hw.2)

theorem bounded : Bornology.IsBounded (shell q R) := by
  refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset ?_
  intro w hw
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hw.2.le.trans (H.range _ (norm_normalize (norm_pos_iff.mp (H.pos.trans hw.1)))).2.1

theorem ray (hu : ‖u‖ = 1) (hr : r ∈ Ioo R (q u)) : r • u ∈ shell q R := by
  have hr' := H.pos.trans hr.1
  unfold shell
  rw [mem_ofPred_eq, unit_smul hu hr', normalize_smul_of_pos hr', normalize_eq_self_of_norm_eq_one hu]
  exact hr

theorem closed_ray (hu : ‖u‖ = 1) (hr : r ∈ Icc R (q u)) : r • u ∈ closure (shell q R) := by
  have hc : Continuous (fun x : ℝ => x • u) := by fun_prop
  exact hc.continuousWithinAt.mem_closure (by rwa [closure_Ioo (H.inner_lt hu).ne])
    (show MapsTo (fun x : ℝ => x • u) (Ioo R (q u)) (shell q R) from fun _ hx => H.ray hu hx)

theorem closed_bounds (hw : w ∈ closure (shell q R)) :
    R ≤ ‖w‖ ∧ ‖w‖ ≤ q (NormedSpace.normalize w) := by
  have := mem_closure_iff_nhdsWithin_neBot.mp hw
  have hR : R ≤ ‖w‖ := le_of_tendsto_of_tendsto (b := 𝓝[shell q R] w) tendsto_const_nhds
    continuous_norm.continuousAt.continuousWithinAt
    (eventually_mem_nhdsWithin.mono fun _ h => h.1.le)
  exact ⟨hR, le_of_tendsto_of_tendsto (b := 𝓝[shell q R] w)
    continuous_norm.continuousAt.continuousWithinAt
    (H.radial_continuous (H.pos.trans_le hR)).continuousWithinAt
    (eventually_mem_nhdsWithin.mono fun _ h => h.2.le)⟩

theorem frontier_cases (hw : w ∈ frontier (shell q R)) :
    ‖w‖ = R ∨ ∃ u : ℂ, ‖u‖ = 1 ∧ w = q u • u := by
  obtain ⟨h1, h2⟩ := H.closed_bounds (frontier_subset_closure hw)
  rcases h1.eq_or_lt with h | h
  · exact .inl h.symm
  rcases h2.eq_or_lt with h' | h'
  · exact .inr ⟨NormedSpace.normalize w, norm_normalize (norm_pos_iff.mp (H.pos.trans h)),
      by rw [← h', norm_smul_normalize]⟩
  · exact (hw.2 (H.isOpen_shell.interior_eq.symm ▸ (show w ∈ shell q R from ⟨h, h'⟩))).elim

theorem preconnected : IsPreconnected (shell q R) := by
  let S := {u : ℂ | ‖u‖ = 1} ×ˢ Ioo (0 : ℝ) 1
  let f : ℂ × ℝ → ℂ := fun x => (R + x.2 * (q x.1 - R)) • x.1
  have hc : ContinuousOn f S :=
    (continuousOn_const.add (continuous_snd.continuousOn.mul
      ((H.continuous.comp (continuous_fst.continuousOn (s := S)) fun _ hx => hx.1).sub
      continuousOn_const))).smul continuous_fst.continuousOn
  have he : f '' S = shell q R := by
    ext w
    constructor
    · rintro ⟨⟨u,x⟩,⟨hu,hx⟩,rfl⟩
      have hp := sub_pos.mpr (H.inner_lt hu)
      exact H.ray hu ⟨lt_add_of_pos_right _ (mul_pos hx.1 hp),
        by linarith [mul_lt_mul_of_pos_right hx.2 hp]⟩
    · intro hw
      have hu := norm_normalize (norm_pos_iff.mp (H.pos.trans hw.1))
      have hp := sub_pos.mpr (H.inner_lt hu)
      refine ⟨(NormedSpace.normalize w, (‖w‖ - R) / (q (NormedSpace.normalize w) - R)),
        ⟨hu, ?_, ?_⟩, ?_⟩
      · exact div_pos (sub_pos.mpr hw.1) hp
      · exact (div_lt_one hp).mpr (sub_lt_sub_right hw.2 R)
      · simp only [f, div_mul_cancel₀ _ hp.ne', add_sub_cancel, norm_smul_normalize]
  rw [← he]
  exact (unit_circle_preconnected.prod isPreconnected_Ioo).image f hc

local notation "E" => (Z - (id : ℂ → ℂ))

/-- Maximum principle for the perturbation of the identity. -/
theorem error_le (hw : w ∈ closure (shell q R)) : ‖E w‖ ≤ B :=
  Complex.norm_le_of_forall_mem_frontier_norm_le H.bounded
    (H.regular.sub differentiable_id.diffContOnCl) H.bound hw

private theorem trace_error (hu : ‖u‖ = 1) :
    E (q u • u) = (1 - q u) • u := by
  rw [Pi.sub_apply, id_eq, H.trace u hu, sub_smul, one_smul]

/-- On the inner circle the outward displacement adds the same amount to
the upper bound for the numerator and the lower bound for the denominator. -/
theorem inner_comparison (hu : ‖u‖ = 1) (hp : q u ≤ p)
    (hw : w ∈ closure (shell q R)) (hr : ‖w‖ = R) :
    ‖E w - (1 - p) • u‖ < ‖w - p • u‖ := by
  have hx := H.error_le (H.closed_ray hu (right_mem_Icc.mpr (H.inner_lt hu).le))
  rw [H.trace_error hu, norm_smul, Real.norm_eq_abs, hu, mul_one] at hx
  have hnum := norm_sub_le (E w) ((1 - p) • u)
  rw [norm_smul, Real.norm_eq_abs, hu, mul_one] at hnum
  have hden := norm_sub_norm_le (p • u) w
  rw [unit_smul hu (H.pos.trans_le ((H.inner_lt hu).le.trans hp)), hr, norm_sub_rev] at hden
  have h : |1 - p| ≤ B + (p - q u) := by
    rw [abs_le] at hx ⊢
    constructor <;> linarith
  linarith [H.error_le hw, H.nonneg, H.gap, (H.range u hu).2.2]

/-- First boundary comparison, with the pole strictly outside the shell. -/
theorem displaced_comparison (hu : ‖u‖ = 1) (hp : q u < p)
    (hw : w ∈ closure (shell q R)) :
    ‖E w - (1 - p) • u‖ ≤ ‖w - p • u‖ := by
  let F : ℂ → ℂ := fun z => (E z - (1 - p) • u) / (z - p • u)
  have hne (z) (hz : z ∈ closure (shell q R)) : z - p • u ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    subst z
    have hx := (H.closed_bounds hz).2
    have hpos := H.pos.trans ((H.inner_lt hu).trans hp)
    rw [unit_smul hu hpos, normalize_smul_of_pos hpos, normalize_eq_self_of_norm_eq_one hu] at hx
    exact hp.not_ge hx
  have hE := (H.regular.sub differentiable_id.diffContOnCl).sub_const ((1 - p) • u)
  have hF : DiffContOnCl ℂ F (shell q R) :=
    ⟨hE.differentiableOn.div (differentiableOn_id.sub_const _) fun z hz => hne z (subset_closure hz),
     hE.continuousOn.div (continuousOn_id.sub continuousOn_const) hne⟩
  have hiff (z) (hz : z ∈ closure (shell q R)) :
      ‖F z‖ ≤ 1 ↔ ‖E z - (1 - p) • u‖ ≤ ‖z - p • u‖ := by
    unfold F
    rw [norm_div, div_le_one (norm_pos_iff.mpr (hne z hz))]
  apply (hiff w hw).mp
  refine Complex.norm_le_of_forall_mem_frontier_norm_le H.bounded hF ?_ hw
  intro z hz
  apply (hiff z (frontier_subset_closure hz)).mpr
  rcases H.frontier_cases hz with hr | ⟨t,ht,rfl⟩
  · exact (H.inner_comparison hu hp.le (frontier_subset_closure hz) hr).le
  rw [H.trace_error ht]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  apply sub_nonneg.mp
  rw [outer_identity ht hu]
  exact mul_nonneg (by linarith [(H.range t ht).1, (H.range u hu).1]) (sq_nonneg _)

/-- Shift the pole back to the outer curve. Since we pass to the limit in
a comparison of lengths, the statement even holds at the pole itself. -/
theorem boundary_le (hu : ‖u‖ = 1) (hw : w ∈ closure (shell q R)) :
    ‖E w - E (q u • u)‖ ≤ ‖w - q u • u‖ := by
  rw [H.trace_error hu]
  have hf : Continuous (fun p : ℝ => ‖E w - (1 - p) • u‖) := by fun_prop
  have hg : Continuous (fun p : ℝ => ‖w - p • u‖) := by fun_prop
  exact le_of_tendsto_of_tendsto (b := 𝓝[>] (q u))
    hf.continuousAt.continuousWithinAt hg.continuousAt.continuousWithinAt
    (eventually_mem_nhdsWithin.mono fun _ hp => H.displaced_comparison hu hp hw)

/-- The limiting quotient is strict throughout the open shell. Its numerator
and denominator extend separately, so no derivative at the pole is required. -/
theorem boundary_lt (hu : ‖u‖ = 1) (hw : w ∈ shell q R) :
    ‖E w - E (q u • u)‖ < ‖w - q u • u‖ := by
  let x := q u • u
  let F := dslope E x
  have hx : x ∉ shell q R := by
    have hp := H.pos.trans (H.inner_lt hu)
    intro hx
    have h := hx.2
    unfold x at h
    rw [unit_smul hu hp, normalize_smul_of_pos hp, normalize_eq_self_of_norm_eq_one hu] at h
    exact lt_irrefl _ h
  have hdiff : DifferentiableOn ℂ F (shell q R) :=
    (differentiableOn_dslope_of_notMem hx).mpr
      (H.regular.sub differentiable_id.diffContOnCl).differentiableOn
  have hquot (z) (hz : z ∈ shell q R) :
      ‖F z‖ = ‖E z - E x‖ / ‖z - x‖ := by
    rw [show F z = slope E x z from dslope_of_ne _ (ne_of_mem_of_not_mem hz hx),
      slope_def_field, norm_div]
  have hpos (z) (hz : z ∈ shell q R) : 0 < ‖z - x‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_mem_of_not_mem hz hx))
  have hle (z) (hz : z ∈ shell q R) : ‖F z‖ ≤ 1 := by
    rw [hquot z hz, div_le_one (hpos z hz)]
    exact H.boundary_le hu (subset_closure hz)
  apply (div_lt_one (hpos w hw)).mp
  rw [← hquot w hw]
  by_contra! h
  have hm : IsMaxOn (norm ∘ F) (shell q R) w := fun z hz => (hle z hz).trans h
  have he := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
    H.preconnected H.isOpen_shell hdiff hw hm
  have heq : EqOn (fun z => ‖E z - E x‖) (fun z => ‖z - x‖) (shell q R) := by
    intro z hz
    have hz' : ‖F z‖ = 1 := (show ‖F z‖ = ‖F w‖ from he hz).trans ((hle w hw).antisymm h)
    rw [hquot z hz, div_eq_iff (hpos z hz).ne', one_mul] at hz'
    exact hz'
  have hr := H.closed_ray hu (left_mem_Icc.mpr (H.inner_lt hu).le)
  have heq' := heq.of_subset_closure
    (((H.regular.sub differentiable_id.diffContOnCl).continuousOn.sub continuousOn_const).norm)
    ((continuousOn_id.sub continuousOn_const).norm) subset_closure (Subset.rfl) hr
  have hi := H.inner_comparison hu le_rfl hr (unit_smul hu H.pos)
  rw [← H.trace_error hu] at hi
  exact hi.ne heq'

/-- The inner-circle estimate for the second quotient, including the
quantitative strictness at the threshold. -/
theorem inner_ratio (hv : v ∈ shell q R) (hd : d ≤ ‖Z v‖)
    (hw : w ∈ closure (shell q R)) (hr : ‖w‖ = R) :
    ‖dslope E v w‖ ≤ 2 * B / (d - B - R) ∧
      2 * B / (d - B - R) < 1 := by
  have hp : 0 < d - B - R := by linarith [H.gap, H.nonneg]
  have h1 := H.error_le (subset_closure hv)
  have h2 := H.error_le hw
  have h3 : ‖Z v‖ - ‖v‖ ≤ ‖E v‖ := norm_sub_norm_le _ _
  have hden : d - B - R ≤ ‖w - v‖ := by
    rw [norm_sub_rev]
    linarith [norm_sub_norm_le v w]
  have hne : w ≠ v := sub_ne_zero.mp (norm_pos_iff.mp (hp.trans_le hden))
  refine ⟨?_, (div_lt_one hp).mpr (by linarith [H.gap])⟩
  rw [dslope_of_ne _ hne, slope_def_field, norm_div]
  exact div_le_div₀ (by linarith [H.nonneg])
    (by linarith [norm_sub_le (E w) (E v)]) hp hden

/-- The second quotient, extended across its pole by the derivative, has
a uniform bound strictly below one on the entire closed shell. -/
theorem divided_difference (hv : v ∈ shell q R) (hd : d ≤ ‖Z v‖) :
    ∃ c : ℝ, c < 1 ∧ ∀ w ∈ closure (shell q R), ‖dslope E v w‖ ≤ c := by
  have hE := H.regular.sub differentiable_id.diffContOnCl
  have hnv := H.isOpen_shell.mem_nhds hv
  have hG : DiffContOnCl ℂ (dslope E v) (shell q R) :=
    ⟨(Complex.differentiableOn_dslope hnv).mpr hE.differentiableOn,
      (continuousOn_dslope (mem_of_superset hnv subset_closure)).mpr
        ⟨hE.continuousOn, hE.differentiableAt' hnv⟩⟩
  obtain ⟨w,hw,hm⟩ := Complex.exists_mem_frontier_isMaxOn_norm H.bounded ⟨v,hv⟩ hG
  refine ⟨‖dslope E v w‖, ?_, fun _ hz => hm hz⟩
  have hne : w ≠ v := ne_of_mem_of_not_mem hv
    (by rw [← H.isOpen_shell.interior_eq]; exact hw.2) |>.symm
  rcases H.frontier_cases hw with hr | ⟨u,hu,rfl⟩
  · obtain ⟨h,ht⟩ := H.inner_ratio hv hd (frontier_subset_closure hw) hr
    exact h.trans_lt ht
  rw [dslope_of_ne _ hne, slope_def_field, norm_div, div_lt_one
    (norm_pos_iff.mpr (sub_ne_zero.mpr hne)), norm_sub_rev, norm_sub_rev (q u • u)]
  exact H.boundary_lt hu hv

/-- Regularity and uniqueness of every interior preimage above the threshold,
including uniqueness against both components of the boundary. -/
theorem regular_unique (hv : v ∈ shell q R) (hd : d ≤ ‖Z v‖) :
    deriv Z v ≠ 0 ∧ ∀ w ∈ closure (shell q R), Z w = Z v → w = v := by
  obtain ⟨c,hc,hG⟩ := H.divided_difference hv hd
  constructor
  · intro h
    have hlt := (hG v (subset_closure hv)).trans_lt hc
    rw [dslope_same, deriv_sub (H.regular.differentiableAt H.isOpen_shell hv)
      differentiableAt_id, h, deriv_id, zero_sub, norm_neg, norm_one] at hlt
    exact lt_irrefl _ hlt
  · intro w hw he
    by_contra hne
    have hlt := (hG w hw).trans_lt hc
    rw [dslope_of_ne _ hne, slope_def_field, Pi.sub_apply, Pi.sub_apply, id_eq, id_eq,
      he, sub_sub_sub_cancel_left, norm_div, norm_sub_rev v,
      div_self (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))] at hlt
    exact lt_irrefl _ hlt

private theorem inner_image (hw : w ∈ closure (shell q R)) (hr : ‖w‖ = R) : ‖Z w‖ < d := by
  have he : ‖Z w - w‖ ≤ B := H.error_le hw
  linarith [norm_sub_norm_le (Z w) w, H.gap, H.nonneg]

theorem interior_preimage (hw : w ∈ closure (shell q R)) (hd : d ≤ ‖Z w‖)
    (h1 : ‖Z w‖ < 1) : w ∈ shell q R := by
  by_contra h
  have hf : w ∈ frontier (shell q R) := ⟨hw, fun hi => h (interior_subset hi)⟩
  rcases H.frontier_cases hf with hr | ⟨u,hu,rfl⟩
  · exact hd.not_gt (H.inner_image hw hr)
  rw [H.trace u hu, hu] at h1
  exact lt_irrefl _ h1

/-- All closed-shell preimages above the threshold are unique. -/
theorem unique (hv : v ∈ closure (shell q R)) (hd : d ≤ ‖Z v‖)
    (hw : w ∈ closure (shell q R)) (he : Z w = Z v) : w = v := by
  by_cases hv' : v ∈ shell q R
  · exact (H.regular_unique hv' hd).2 w hw he
  have hd' : d ≤ ‖Z w‖ := he.symm ▸ hd
  by_cases hw' : w ∈ shell q R
  · exact ((H.regular_unique hw' hd').2 v hv he.symm).symm
  have hvf : v ∈ frontier (shell q R) := ⟨hv, fun hi => hv' (interior_subset hi)⟩
  have hwf : w ∈ frontier (shell q R) := ⟨hw, fun hi => hw' (interior_subset hi)⟩
  rcases H.frontier_cases hvf with hr | ⟨t,ht,rfl⟩
  · exact (hd.not_gt (H.inner_image hv hr)).elim
  rcases H.frontier_cases hwf with hr | ⟨u,hu,rfl⟩
  · exact (hd'.not_gt (H.inner_image hw hr)).elim
  rw [H.trace t ht, H.trace u hu] at he
  rw [he]

private theorem preconnected_target : IsPreconnected {z : ℂ | d ≤ ‖z‖ ∧ ‖z‖ < 1} := by
  have hd : 0 < d := by linarith [H.gap, H.pos, H.nonneg]
  let S := {u : ℂ | ‖u‖ = 1} ×ˢ Ico d 1
  let f : ℂ × ℝ → ℂ := fun x => x.2 • x.1
  have he : f '' S = {z : ℂ | d ≤ ‖z‖ ∧ ‖z‖ < 1} := by
    ext z
    constructor
    · rintro ⟨⟨u,r⟩,⟨hu,hr⟩,rfl⟩
      change d ≤ ‖r • u‖ ∧ ‖r • u‖ < 1
      rw [unit_smul hu (hd.trans_le hr.1)]
      exact hr
    · intro hz
      exact ⟨(NormedSpace.normalize z, ‖z‖),
        ⟨norm_normalize (norm_pos_iff.mp (hd.trans_le hz.1)), hz⟩, norm_smul_normalize z⟩
  rw [← he]
  exact (unit_circle_preconnected.prod isPreconnected_Ico).image f
    (continuous_snd.smul continuous_fst).continuousOn

private theorem open_image (hw : w ∈ closure (shell q R)) (hd : d ≤ ‖Z w‖)
    (h1 : ‖Z w‖ < 1) : Z w ∈ interior (Z '' closure (shell q R)) := by
  have hi := H.interior_preimage hw hd h1
  have hnv := H.isOpen_shell.mem_nhds hi
  have ha := (H.regular.differentiableOn.analyticAt hnv).hasStrictDerivAt
  rw [mem_interior_iff_mem_nhds, ← ha.map_nhds_eq (H.regular_unique hi hd).1]
  exact image_mem_map (mem_of_superset hnv subset_closure)

/-- Compactness, the local inverse theorem and connectedness give full
coverage of the target annulus, including its boundary circles. -/
theorem onto {z : ℂ} (hz : d ≤ ‖z‖) (h1 : ‖z‖ ≤ 1) :
    z ∈ Z '' closure (shell q R) := by
  rcases h1.eq_or_lt with hu | hlt
  · exact ⟨q z • z, H.closed_ray hu (right_mem_Icc.mpr (H.inner_lt hu).le), H.trace z hu⟩
  have hd : d < 1 := (H.range 1 norm_one).2.2.trans_le (H.range 1 norm_one).2.1
  have hl := H.closed_ray (norm_one (α := ℂ)) (left_mem_Icc.mpr (H.inner_lt norm_one).le)
  have hr := H.closed_ray (norm_one (α := ℂ)) (right_mem_Icc.mpr (H.inner_lt norm_one).le)
  have hl' := H.inner_image hl (unit_smul norm_one H.pos)
  have hr' : d ≤ ‖Z (q 1 • (1 : ℂ))‖ := by rw [H.trace _ norm_one, norm_one]; exact hd.le
  obtain ⟨w,hw,he⟩ := H.preconnected.closure.intermediate_value hl hr
    H.regular.continuousOn.norm (show d ∈ Icc _ _ from ⟨hl'.le, hr'⟩)
  change ‖Z w‖ = d at he
  have hmem := H.open_image hw he.ge (he.trans_lt hd)
  have hc := (H.bounded.isCompact_closure.image_of_continuousOn H.regular.continuousOn).isClosed
  apply interior_subset
  refine H.preconnected_target.subset_of_closure_inter_subset isOpen_interior
    ⟨Z w, ⟨he.ge, he.trans_lt hd⟩, hmem⟩ ?_ (show z ∈ _ from ⟨hz, hlt⟩)
  rintro y ⟨hy,hy'⟩
  obtain ⟨a,ha,rfl⟩ := closure_minimal interior_subset hc hy
  exact H.open_image ha hy'.1 hy'.2

/-- Existence and uniqueness on the full closed target. -/
theorem exists_unique {z : ℂ} (hz : d ≤ ‖z‖) (h1 : ‖z‖ ≤ 1) :
    ∃! w : ℂ, w ∈ closure (shell q R) ∧ Z w = z := by
  obtain ⟨v,hv,rfl⟩ := H.onto hz h1
  exact ⟨v, ⟨hv,rfl⟩, fun _ hw => H.unique hv hz hw.1 hw.2⟩

end Data

/-- The inverse selected on the closed target annulus. -/
def inverse (q : ℂ → ℝ) (R : ℝ) (Z : ℂ → ℂ) : ℂ → ℂ :=
  Function.invFunOn Z (closure (shell q R))

namespace Data
variable (H : Data q R B d Z)
include H

theorem inverse_spec {z : ℂ} (hz : d ≤ ‖z‖) (h1 : ‖z‖ ≤ 1) :
    inverse q R Z z ∈ closure (shell q R) ∧ Z (inverse q R Z z) = z :=
  Function.invFunOn_pos (H.onto hz h1)

theorem inverse_trace (hu : ‖u‖ = 1) : inverse q R Z u = q u • u := by
  have h1 : d ≤ ‖u‖ := (H.range u hu).2.2.le.trans ((H.range u hu).2.1.trans hu.ge)
  obtain ⟨hw,he⟩ := H.inverse_spec h1 hu.le
  exact H.unique (H.closed_ray hu (right_mem_Icc.mpr (H.inner_lt hu).le))
    (by rwa [H.trace u hu]) hw (he.trans (H.trace u hu).symm)

theorem inverse_regular {z : ℂ} (hz : d ≤ ‖z‖) (h1 : ‖z‖ < 1) :
    inverse q R Z z ∈ shell q R ∧ deriv Z (inverse q R Z z) ≠ 0 := by
  obtain ⟨hw,he⟩ := H.inverse_spec hz h1.le
  have hd : d ≤ ‖Z (inverse q R Z z)‖ := by rwa [he]
  have h := H.interior_preimage hw hd (by rwa [he])
  exact ⟨h, (H.regular_unique h hd).1⟩

/-- Continuity up to both target circles follows directly by compactness
and uniqueness on the closed shell. -/
theorem inverse_continuous :
    ContinuousOn (inverse q R Z) {z : ℂ | d ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := by
  intro z hz
  obtain ⟨hw,he⟩ := H.inverse_spec hz.1 hz.2
  have hd : d ≤ ‖Z (inverse q R Z z)‖ := by rw [he]; exact hz.1
  intro U hU
  obtain ⟨V,hVU,hV,hv⟩ := mem_nhds_iff.mp hU
  have hc := ((H.bounded.isCompact_closure.diff hV).image_of_continuousOn
    (H.regular.continuousOn.mono sdiff_subset)).isClosed
  have hn : z ∈ (Z '' (closure (shell q R) \ V))ᶜ := by
    rintro ⟨a,ha,ha'⟩
    exact ha.2 ((H.unique hw hd ha.1 (ha'.trans he.symm)).symm ▸ hv)
  change ∀ᶠ y in 𝓝[{z : ℂ | d ≤ ‖z‖ ∧ ‖z‖ ≤ 1}] z, inverse q R Z y ∈ U
  filter_upwards [eventually_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (hc.isOpen_compl.eventually_mem hn)] with y hy hy'
  obtain ⟨ha,hb⟩ := H.inverse_spec hy.1 hy.2
  apply hVU
  by_contra h
  exact hy' ⟨_,⟨ha,h⟩,hb⟩

/-- On the open target the selected inverse agrees locally with the inverse
provided by the holomorphic inverse function theorem. -/
theorem inverse_derivative {z : ℂ} (hz : d < ‖z‖) (h1 : ‖z‖ < 1) :
    HasStrictDerivAt (inverse q R Z) (deriv Z (inverse q R Z z))⁻¹ z := by
  obtain ⟨hw,hne⟩ := H.inverse_regular hz.le h1
  have he := (H.inverse_spec hz.le h1.le).2
  have hnh := H.isOpen_shell.mem_nhds hw
  have ha := (H.regular.differentiableOn.analyticAt hnh).hasStrictDerivAt
  have hinv : ∀ᶠ w in 𝓝 (inverse q R Z z), inverse q R Z (Z w) = w := by
    have hd : d < ‖Z (inverse q R Z z)‖ := by rwa [he]
    filter_upwards [hnh, ha.hasDerivAt.continuousAt.norm.eventually (Ioi_mem_nhds hd)]
      with w hw' hd'
    have hp := subset_closure hw'
    exact H.unique hp (le_of_lt hd') (Function.invFunOn_apply_mem hp)
      (Function.invFunOn_apply_eq hp)
  have h := ha.to_local_left_inverse hne hinv
  rwa [he] at h

theorem inverse_analytic :
    AnalyticOnNhd ℂ (inverse q R Z) {z : ℂ | d < ‖z‖ ∧ ‖z‖ < 1} := by
  have ho : IsOpen {z : ℂ | d < ‖z‖ ∧ ‖z‖ < 1} :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  refine DifferentiableOn.analyticOnNhd ?_ ho
  exact fun z hz => (H.inverse_derivative hz.1 hz.2).hasDerivAt.differentiableAt.differentiableWithinAt

theorem inverse_error {z : ℂ} (hz : d ≤ ‖z‖) (h1 : ‖z‖ ≤ 1) :
    ‖inverse q R Z z - z‖ ≤ B := by
  obtain ⟨hw,he⟩ := H.inverse_spec hz h1
  have h := H.error_le hw
  rwa [Pi.sub_apply, id_eq, he, norm_sub_rev] at h

end Data

/-- Radial boundary inversion with only continuous trace. The selected inverse
has the same uniform error bound as the original map, and is regular at every
interior solution, including those above the inner target circle. -/
theorem radial_inverse (H : Data q R B d Z) :
    ∃ g : ℂ → ℂ,
      ContinuousOn g {z : ℂ | d ≤ ‖z‖ ∧ ‖z‖ ≤ 1} ∧
      AnalyticOnNhd ℂ g {z : ℂ | d < ‖z‖ ∧ ‖z‖ < 1} ∧
      (∀ u : ℂ, ‖u‖ = 1 → g u = q u • u) ∧
      ∀ z : ℂ, d ≤ ‖z‖ → ‖z‖ ≤ 1 →
        g z ∈ closure (shell q R) ∧ Z (g z) = z ∧ ‖g z - z‖ ≤ B ∧
        (∀ w ∈ closure (shell q R), Z w = z → w = g z) ∧
        (‖z‖ < 1 → g z ∈ shell q R ∧ deriv Z (g z) ≠ 0) := by
  refine ⟨inverse q R Z, H.inverse_continuous, H.inverse_analytic,
    fun _ hu => H.inverse_trace hu, fun z hz h1 => ?_⟩
  obtain ⟨hw,he⟩ := H.inverse_spec hz h1
  exact ⟨hw, he, H.inverse_error hz h1,
    fun _ hv hv' => H.unique hw (by rwa [he]) hv (hv'.trans he.symm), H.inverse_regular hz⟩

#print axioms outer_identity
#print axioms Data.inner_comparison
#print axioms Data.displaced_comparison
#print axioms Data.boundary_lt
#print axioms Data.inner_ratio
#print axioms Data.divided_difference
#print axioms Data.regular_unique

#print axioms Data.exists_unique
#print axioms Data.inverse_spec
#print axioms Data.inverse_regular
#print axioms Data.inverse_trace
#print axioms Data.inverse_continuous
#print axioms Data.inverse_derivative
#print axioms Data.inverse_analytic
#print axioms radial_inverse

end Wigner.Oval.BoundaryQuotient
