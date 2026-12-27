module
public import CoherentCauchy

@[expose] public section

/-! Uniform bounds for the two line derivatives of the actual cutoff profile.
On the projected segment the cutoff is locally constant, including both endpoints. -/
noncomputable section
namespace Wigner.Oval
open Real MeasureTheory Set Filter Topology Metric Wigner.Fock Wigner.Strip.Interior

private def TwoBounds (f : ℝ → ℝ) (x A B C : ℝ) : Prop :=
  |f x| ≤ A ∧ ∃ (g : ℝ → ℝ) (c : ℝ), (∀ᶠ y in 𝓝 x, HasDerivAt f (g y) y) ∧
    HasDerivAt g c x ∧ |g x| ≤ B ∧ |c| ≤ C

namespace TwoBounds
variable {f g : ℝ → ℝ} {x A B C D E F : ℝ}

private theorem derivs (hf : TwoBounds f x A B C) :
    DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ (deriv f) x ∧ |deriv (deriv f) x| ≤ C := by
  obtain ⟨_,u,c,hf,hu,_,hc⟩ := hf
  have he : deriv f =ᶠ[𝓝 x] u := hf.mono (fun _ hy => hy.deriv)
  have hv := hu.congr_of_eventuallyEq he
  exact ⟨hf.self_of_nhds.differentiableAt, hv.differentiableAt, by rwa [hv.deriv]⟩

private theorem congr (hf : TwoBounds f x A B C) (he : g =ᶠ[𝓝 x] f) :
    TwoBounds g x A B C := by
  obtain ⟨ha,u,c,hd,hu,hb,hc⟩ := hf
  refine ⟨he.eq_of_nhds ▸ ha,u,c,?_,hu,hb,hc⟩
  filter_upwards [he.eventuallyEq_nhds,hd] with y hy hdy
  exact hdy.congr_of_eventuallyEq hy

private theorem const {v : ℝ} (ha : |v| ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) :
    TwoBounds (fun _ => v) x A B C :=
  ⟨ha,fun _ => 0,0,Eventually.of_forall (fun y => hasDerivAt_const y v),
    hasDerivAt_const x 0, by simpa using hb, by simpa using hc⟩

private theorem prod_bound {v w U V : ℝ} (hv : |v| ≤ U) (hw : |w| ≤ V) : |v*w| ≤ U*V := by
  rw [abs_mul]
  exact mul_le_mul hv hw (abs_nonneg _) ((abs_nonneg _).trans hv)

private theorem mul (hf : TwoBounds f x A B C) (hg : TwoBounds g x D E F) :
    TwoBounds (fun y => f y * g y) x (A*D) (B*D+A*E) (C*D+B*E+(B*E+A*F)) := by
  obtain ⟨ha,u,c,hdf,hu,hb,hc⟩ := hf
  obtain ⟨hd,v,r,hdg,hv,he,hr⟩ := hg
  have hfx := hdf.self_of_nhds
  have hgx := hdg.self_of_nhds
  refine ⟨prod_bound ha hd,fun y => u y * g y + f y * v y,
    c*g x + u x*v x + (u x*v x + f x*r),?_,
    (hu.mul hgx).add (hfx.mul hv),?_,?_⟩
  · filter_upwards [hdf,hdg] with y hy hy'
    exact hy.mul hy'
  · exact (abs_add_le _ _).trans (add_le_add (prod_bound hb hd) (prod_bound ha he))
  · exact (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (prod_bound hc hd) (prod_bound hb he)))
      ((abs_add_le _ _).trans (add_le_add (prod_bound hb he) (prod_bound ha hr))))

private theorem slope_one (hf : TwoBounds f (g x) A B C)
    {m : ℝ} (hm : |m| = 1) (hg : ∀ y, HasDerivAt g m y) :
    TwoBounds (fun y => f (g y)) x A B C := by
  obtain ⟨ha,u,c,hf,hu,hb,hc⟩ := hf
  refine ⟨ha,fun y => u (g y)*m,c*m*m,?_,(hu.comp x (hg x)).mul_const m,?_,?_⟩
  · filter_upwards [(hg x).continuousAt.tendsto.eventually hf] with y hy
    exact hy.comp y (hg y)
  · rwa [abs_mul,hm,mul_one]
  · rwa [abs_mul,abs_mul,hm,mul_one,mul_one]

private theorem complex_disc {V : Set ℂ} {G : ℂ → ℂ} {δ : ℝ}
    (hδ : 0 < δ) (ho : IsOpen V) (ha : AnalyticOnNhd ℂ G V)
    (hd : closedBall (x:ℂ) δ ⊆ V) (hb : ∀ z ∈ closedBall (x:ℂ) δ, ‖G z‖ ≤ A) :
    TwoBounds (fun y : ℝ => (G y).re) x A (A/δ) (2*A/δ^2) := by
  have hx := mem_closedBall_self (x := (x:ℂ)) hδ.le
  have hc := ha.differentiableOn.diffContOnCl_ball hd
  have hs (z : ℂ) (hz : z ∈ sphere (x:ℂ) δ) := hb z (sphere_subset_closedBall hz)
  refine ⟨(Complex.abs_re_le_norm _).trans (hb _ hx),
    fun y : ℝ => (deriv G y).re, (deriv (deriv G) (x:ℂ)).re,?_,
    (ha.deriv _ (hd hx)).differentiableAt.hasDerivAt.real_of_complex,?_,?_⟩
  · filter_upwards [(Complex.continuous_ofReal.continuousAt (x := x)).tendsto.eventually
      (ho.eventually_mem (hd hx))] with y hy
    exact (ha _ hy).differentiableAt.hasDerivAt.real_of_complex
  · exact (Complex.abs_re_le_norm _).trans
      (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ hc hs)
  · refine (Complex.abs_re_le_norm _).trans ?_
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hδ hc hs
    rw [show iteratedDeriv 2 G = deriv (deriv G) by
      exact (iteratedDeriv_succ (f := G) (n := 1)).trans (congrArg deriv iteratedDeriv_one),
      Nat.factorial_two, Nat.cast_ofNat] at h
    exact h

private theorem cutoff {a b ρ : ℝ} {χ : ℝ → ℝ}
    (hab : a ≤ b) (hρ : 0 < ρ) (hχ : ∀ v ∈ Icc (0:ℝ) (2*ρ), χ v = 1)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (h : ∀ v ∈ Icc (0:ℝ) (3*ρ), TwoBounds χ v 1 B C)
    (hx : infDist x (Icc a b) ≤ 3*ρ) :
    TwoBounds (fun y => χ (infDist y (Icc a b))) x 1 B C := by
  have hx' : infDist x (Icc a b) ∈ Icc (0:ℝ) (3*ρ) := ⟨infDist_nonneg,hx⟩
  by_cases hv : x < a
  · have he (y : ℝ) (hy : y < a) : infDist y (Icc a b) = a-y := by
      apply le_antisymm
      · apply (infDist_le_dist_of_mem (left_mem_Icc.mpr hab)).trans_eq
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hy)]
        ring
      · apply (le_infDist (nonempty_Icc.mpr hab)).mpr
        intro z hz
        rw [Real.dist_eq]
        linarith [neg_le_abs (y-z), hz.1]
    rw [he x hv] at hx'
    refine ((h _ hx').slope_one (g := fun y => a-y)
      (show |(-1:ℝ)| = 1 by norm_num) (fun y => (hasDerivAt_id' y).const_sub _)).congr ?_
    filter_upwards [eventually_lt_nhds hv] with y hy
    rw [he y hy]
  by_cases hw : b < x
  · have he (y : ℝ) (hy : b < y) : infDist y (Icc a b) = y-b := by
      apply le_antisymm
      · apply (infDist_le_dist_of_mem (right_mem_Icc.mpr hab)).trans_eq
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy)]
      · apply (le_infDist (nonempty_Icc.mpr hab)).mpr
        intro z hz
        rw [Real.dist_eq]
        linarith [le_abs_self (y-z), hz.2]
    rw [he x hw] at hx'
    refine ((h _ hx').slope_one (g := fun y => y-b)
      (show |(1:ℝ)| = 1 by norm_num) (fun y => (hasDerivAt_id' y).sub_const _)).congr ?_
    filter_upwards [eventually_gt_nhds hw] with y hy
    rw [he y hy]
  have hi : x ∈ Icc a b := ⟨le_of_not_gt hv,le_of_not_gt hw⟩
  have hd : infDist x (Icc a b) < 2*ρ := by rw [infDist_zero_of_mem hi]; positivity
  apply (const (show |(1:ℝ)| ≤ 1 by norm_num) hB hC).congr
  filter_upwards [(continuous_infDist_pt (Icc a b)).continuousAt.tendsto.eventually
    (eventually_lt_nhds hd)] with y hy
  exact hχ _ ⟨infDist_nonneg,hy.le⟩
end TwoBounds

variable {K : Set ℂ} {R δ ε ρ : ℝ} {l u : ℝ → ℝ} {G : ℝ → ℂ → ℂ} {χ : ℝ → ℝ}
    (hc : ∀ t, ∃ V W, SegmentRampChart R δ ε V W K t (l t) (u t) (G t))
    (hp : ∀ t, lineProjection t '' K = Icc (l t) (u t))
    (hρ : 0 < ρ) (hδ : 3*ρ ≤ δ) (hχ : ∀ v, χ v ∈ Icc (0:ℝ) 1)
    (hone : ∀ v ∈ Icc (0:ℝ) (2*ρ), χ v = 1) (hcut : ∀ v, 3*ρ ≤ v → χ v = 0)
    (hs : ContDiff ℝ 2 χ)

include hρ hχ hs in
private theorem cutoff_two :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ v ∈ Icc (0:ℝ) (3*ρ), TwoBounds χ v 1 B C := by
  have hd : ContDiff ℝ 1 (deriv χ) := ContDiff.deriv' (n := 1) hs
  have hk := isCompact_Icc (a := (0:ℝ)) (b := 3*ρ)
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hd.continuous.continuousOn
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn (hd.continuous_deriv le_rfl).continuousOn
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) (3*ρ) := ⟨le_rfl,by positivity⟩
  refine ⟨B,C,(norm_nonneg _).trans (hB 0 h0),(norm_nonneg _).trans (hC 0 h0),?_⟩
  intro v hv
  refine ⟨by rw [abs_of_nonneg (hχ _).1]; exact (hχ _).2,
    deriv χ,deriv (deriv χ) v,Eventually.of_forall (fun y => (hs.differentiable (by norm_num) y).hasDerivAt),
    (hd.differentiable one_ne_zero v).hasDerivAt,?_,?_⟩
  · simpa only [Real.norm_eq_abs] using hB v hv
  · simpa only [Real.norm_eq_abs] using hC v hv

include hc hp hρ hδ hχ hone hcut hs in
/-- The chart continuation and a fixed twice continuously differentiable cutoff
supply all derivative hypotheses of the physical error comparison. -/
theorem ovalGamma_segment_derivatives :
    let j := ovalFamilyGamma K l u G χ
    (∀ t, Differentiable ℝ (fun x => j (t,x))) ∧
      (∀ t, Differentiable ℝ (deriv (fun x => j (t,x)))) ∧
      ∃ L : ℝ, 0 ≤ L ∧ ∀ t x, |deriv (deriv (fun y => j (t,y))) x| ≤ L := by
  intro j
  obtain ⟨B,C,hB,hC,hχ'⟩ := cutoff_two hρ hχ hs
  obtain ⟨_,_,h₀⟩ := hc 0
  let A := segmentInteriorBound R δ ε
  have hA : 0 ≤ A := h₀.interiorBound_nonneg
  have hd := h₀.width
  let L := C*A + B*(A/δ) + (B*(A/δ) + 1*(2*A/δ^2))
  have hL : 0 ≤ L := by unfold L; positivity
  have ht (t x : ℝ) : TwoBounds (fun y => j (t,y)) x (1*A) (B*A + 1*(A/δ)) L := by
    obtain ⟨V,W,h⟩ := hc t
    change TwoBounds (fun y => χ (infDist y (lineProjection t '' K)) *
      (interiorF (G t) (l t) (u t) y).re) x _ _ _
    rw [hp t]
    rcases le_or_gt (infDist x (Icc (l t) (u t))) (3*ρ) with hx | hx
    · have hleft := TwoBounds.cutoff h.order.le hρ hone hB hC hχ' hx
      obtain ⟨y,hy,he⟩ := isCompact_Icc.exists_infDist_eq_dist (nonempty_Icc.mpr h.order.le) x
      rw [he,Real.dist_eq,abs_le] at hx
      have hx' : x ∈ Icc (l t - 3*ρ) (u t + 3*ρ) :=
        ⟨by linarith [hy.1,hx.1], by linarith [hy.2,hx.2]⟩
      obtain ⟨hsub,hbound⟩ := h.expanded_disc hδ hx'
      have hH := halfHilbert_slice h.convex h.opened
        (h.mem_segment (left_mem_Icc.mpr h.order.le))
        (h.mem_segment (right_mem_Icc.mpr h.order.le)) (h.analytic.mono h.sub)
      have ha : AnalyticOnNhd ℂ (interiorF (G t) (l t) (u t)) V :=
        fun w hw => analyticAt_const.fun_sub (hH w hw).deriv
      exact hleft.mul (TwoBounds.complex_disc h.width h.opened ha hsub hbound)
    · apply (TwoBounds.const (v := 0) (by rw [abs_zero]; positivity) (by positivity) hL).congr
      filter_upwards [(continuous_infDist_pt (Icc (l t) (u t))).continuousAt.tendsto.eventually
        (eventually_gt_nhds hx)] with y hy
      rw [hcut _ hy.le, zero_mul]
  exact ⟨fun t x => (ht t x).derivs.1,fun t x => (ht t x).derivs.2.1,
    L,hL,fun t x => (ht t x).derivs.2.2⟩

include hc hp hρ hδ hχ hone hcut hs in
/-- Uniform in the scale. No derivative bound for the continued filter is assumed. -/
theorem ovalGamma_segment_error_norm (hj : Measurable (ovalFamilyGamma K l u G χ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, ∀ hh : 0 < h,
      ‖ovalError hh hj (ovalGamma_segment_bound hc hp hδ hχ hcut)‖ ≤ C*h := by
  obtain ⟨hd,hd',L,hL,hb⟩ := ovalGamma_segment_derivatives hc hp hρ hδ hχ hone hcut hs
  exact ⟨L/4,by positivity,fun h hh =>
    (ovalError_norm_le hh hj (ovalGamma_segment_bound hc hp hδ hχ hcut)
      hd hd' hb).trans_eq (by ring)⟩

#print axioms ovalGamma_segment_derivatives
#print axioms ovalGamma_segment_error_norm
end Wigner.Oval
