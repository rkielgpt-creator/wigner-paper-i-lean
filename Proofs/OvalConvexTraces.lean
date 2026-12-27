module
public import OvalConvexRadial
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

@[expose] public section

/-! One-sided slopes for a compact convex radial mask.

First squeeze the right derivative of a convex function on the real line between
a one-sided derivative and a moving secant. Then restrict the gauge of the mask
to a tangent line and transport both traces to the squared radial profile.
-/

noncomputable section
namespace Wigner.Oval
open Real Set Filter Topology Metric

variable {F : ℝ → ℝ} {x : ℝ}

private theorem slope_double (F : ℝ → ℝ) (x t : ℝ) :
    slope F t (2*t-x) = 2*slope F x (2*t-x) - slope F x t := by
  rw [slope_def_field,slope_def_field,slope_def_field,
    show 2*t-x-t = t-x by ring,show 2*t-x-x = 2*(t-x) by ring]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

private theorem slope_double_tendsto {d : ℝ} {S : Set ℝ} (hx : x ∉ S)
    (hs : ∀ t ∈ S, 2*t-x ∈ S) (hd : HasDerivWithinAt F d S x) :
    Tendsto (fun t => slope F t (2*t-x)) (𝓝[S] x) (𝓝 d) := by
  have h := (hasDerivWithinAt_iff_tendsto_slope' hx).mp hd
  have he : Tendsto (fun t => 2*t-x) (𝓝[S] x) (𝓝[S] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hh : Continuous (fun t : ℝ => 2*t-x) := by fun_prop
      simpa only [show 2*x-x=x by ring] using (hh.tendsto x).mono_left
        (nhdsWithin_le_nhds (s:=S))
    · filter_upwards [self_mem_nhdsWithin] with t ht using hs t ht
  simpa only [Function.comp_def,slope_double,show 2*d-d=d by ring] using
    ((h.comp he).const_mul 2).sub h

private theorem in_line (x : ℝ) : x ∈ interior (univ : Set ℝ) := by simp

/-- Each bound uses two secants based at the same point, at distances |t-x| and 2|t-x|. -/
theorem convex_rightDeriv_bounds (hf : ConvexOn ℝ univ F) (x t : ℝ) :
    (x < t → derivWithin F (Ioi x) x ≤ derivWithin F (Ioi t) t ∧
      derivWithin F (Ioi t) t ≤ 2*slope F x (2*t-x)-slope F x t) ∧
    (t < x → 2*slope F x (2*t-x)-slope F x t ≤ derivWithin F (Ioi t) t ∧
      derivWithin F (Ioi t) t ≤ derivWithin F (Iio x) x) := by
  rw [← slope_double]
  constructor
  · intro h
    exact ⟨hf.monotoneOn_rightDeriv (in_line x) (in_line t) h.le,
      hf.rightDeriv_le_slope_of_mem_interior (in_line t) (mem_univ _) (by linarith)⟩
  · intro h
    refine ⟨?_,(hf.rightDeriv_le_slope_of_mem_interior (in_line t) (mem_univ x) h).trans
      (hf.slope_le_leftDeriv_of_mem_interior (mem_univ t) (in_line x) h)⟩
    rw [slope_comm]
    exact (hf.slope_le_leftDeriv_of_mem_interior (mem_univ _) (in_line t) (by linarith)).trans
      (hf.leftDeriv_le_rightDeriv_of_mem_interior (in_line t))

/-- The right derivative has its own value as right trace and the left derivative as left trace. -/
theorem convex_rightDeriv_traces (hf : ConvexOn ℝ univ F) (x : ℝ) :
    Tendsto (fun t => derivWithin F (Ioi t) t) (𝓝[>] x) (𝓝 (derivWithin F (Ioi x) x)) ∧
    Tendsto (fun t => derivWithin F (Ioi t) t) (𝓝[<] x) (𝓝 (derivWithin F (Iio x) x)) := by
  constructor
  · have hd := hf.hasDerivWithinAt_rightDeriv_of_mem_interior (in_line x)
    have hb := slope_double_tendsto self_notMem_Ioi
      (fun t (ht : x < t) => show x < 2*t-x by linarith) hd
    have he := show ∀ᶠ t in 𝓝[>] x, derivWithin F (Ioi x) x ≤ derivWithin F (Ioi t) t ∧
        derivWithin F (Ioi t) t ≤ slope F t (2*t-x) by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [slope_double]
      exact (convex_rightDeriv_bounds hf x t).1 ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (he.mono fun _ h => h.1) (he.mono fun _ h => h.2)
  · have hd := hf.hasDerivWithinAt_leftDeriv_of_mem_interior (in_line x)
    have hb := slope_double_tendsto self_notMem_Iio
      (fun t (ht : t < x) => show 2*t-x < x by linarith) hd
    have he := show ∀ᶠ t in 𝓝[<] x, slope F t (2*t-x) ≤ derivWithin F (Ioi t) t ∧
        derivWithin F (Ioi t) t ≤ derivWithin F (Iio x) x by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [slope_double]
      exact (convex_rightDeriv_bounds hf x t).2 ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hb tendsto_const_nhds
      (he.mono fun _ h => h.1) (he.mono fun _ h => h.2)

variable {K : Set ℂ} {r : ℝ → ℝ} {a t κ l : ℝ}

/-- A strictly positive lower bound on the squared profile supplies the origin neighborhood. -/
theorem HasRadialMask.nhds_zero_of_lower (hr : HasRadialMask K r) (hk : IsCompact K)
    (hκ : 0 < κ) (hl : 0 < l) (hs : ∀ t, l ≤ κ*r t^2) : K ∈ 𝓝 (0:ℂ) := by
  let b := √(l/κ)
  have hb : 0 < b := sqrt_pos.mpr (div_pos hl hκ)
  have hbr (t) : b ≤ r t := sqrt_le_iff.mpr ⟨hr.1 t,(div_le_iff₀ hκ).mpr (by
    rw [mul_comm]; exact hs t)⟩
  refine mem_of_superset (ball_mem_nhds (0:ℂ) hb) ?_
  intro z hz
  by_cases h : z = 0
  · subst z
    have ht : Tendsto (fun u : ℝ => circleMap 0 u 0) (𝓝[>] 0) (𝓝 (0:ℂ)) := by
      simpa [circleMap] using (Complex.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    apply hk.isClosed.mem_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb)]
      with u hu hu'
    exact (hr.2 _ u hu).mpr ((show u < b from hu').le.trans (hbr 0))
  · rw [mem_ball,dist_zero_right] at hz
    simpa only [circleMap_zero_norm_arg] using
      (hr.2 z.arg ‖z‖ (norm_pos_iff.mpr h)).mpr (hz.le.trans (hbr z.arg))

/-- The mask condition identifies the radius with the reciprocal of the gauge on the circle. -/
theorem HasRadialMask.eq_inv_gauge (hr : HasRadialMask K r) (hk : IsCompact K)
    (hc : Convex ℝ K) (hi : K ∈ 𝓝 (0:ℂ)) (t : ℝ) :
    r t = (gauge K (circleMap 0 1 t))⁻¹ := by
  let g := gauge K (circleMap 0 1 t)
  have hg : 0 < g := (gauge_pos (absorbent_nhds_zero hi) (hk.isVonNBounded ℝ)).mpr
    (circleMap_ne_center one_ne_zero)
  have hm {x : ℝ} (hx : 0 < x) : x ≤ r t ↔ x ≤ g⁻¹ := by
    have he : circleMap 0 x t = x • circleMap 0 1 t := by
      simp [circleMap,Complex.real_smul]
    rw [← hr.2 t x hx,he,← hk.isClosed.closure_eq,
      ← gauge_le_one_iff_mem_closure hc hi,gauge_smul_of_nonneg hx.le,smul_eq_mul,
      ← one_div,le_div_iff₀ hg]
  have hm' : g⁻¹ ≤ r t := (hm (inv_pos.mpr hg)).mpr le_rfl
  exact le_antisymm ((hm ((inv_pos.mpr hg).trans_le hm')).mp le_rfl) hm'

/-- Tangent line at the unit point of angle a, parametrized by signed distance. -/
private def linePoint (a y : ℝ) : ℂ := circleMap 0 1 a * (1 + y * Complex.I)

private theorem lineGauge_convex (hc : Convex ℝ K) (hi : K ∈ 𝓝 (0:ℂ)) (a : ℝ) :
    ConvexOn ℝ univ (fun y => gauge K (linePoint a y)) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ u v hu hv huv
  have he : linePoint a (u • x + v • y) = u • linePoint a x + v • linePoint a y := by
    have huv' : (u:ℂ)+v = 1 := by exact_mod_cast huv
    simp only [linePoint,smul_eq_mul,Complex.real_smul,Complex.ofReal_add,Complex.ofReal_mul]
    linear_combination -(circleMap 0 1 a) * huv'
  dsimp only
  rw [he]
  exact (gauge_add_le hc (absorbent_nhds_zero hi) _ _).trans_eq (by
    rw [gauge_smul_of_nonneg hu,gauge_smul_of_nonneg hv])

private theorem circle_linePoint (a t : ℝ) (ht : 0 < cos (t-a)) :
    circleMap 0 1 t = cos (t-a) • linePoint a (tan (t-a)) := by
  have he : circleMap 0 1 a * circleMap 0 1 (t-a) = circleMap 0 1 t := by
    rw [circleMap_zero_mul,one_mul,add_sub_cancel]
  have hs : cos (t-a) * tan (t-a) = sin (t-a) := by
    rw [Real.tan_eq_sin_div_cos,mul_div_cancel₀ _ ht.ne']
  rw [← he,linePoint,Complex.real_smul,circleMap_zero 1 (t-a),Complex.ofReal_one,one_mul,
    Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,← hs,Complex.ofReal_mul]
  ring

private def lineGauge (K : Set ℂ) (a y : ℝ) := gauge K (linePoint a y)
private def chart (a t : ℝ) := tan (t-a)
private def denom (K : Set ℂ) (a t : ℝ) := cos (t-a) * lineGauge K a (chart a t)
private def chartSet (a : ℝ) := {t | t-a ∈ Ioo (-(π/2)) (π/2)}

private theorem denom_eq (K : Set ℂ) (ht : t ∈ chartSet a) :
    denom K a t = gauge K (circleMap 0 1 t) := by
  rw [circle_linePoint a t (cos_pos_of_mem_Ioo ht),
    gauge_smul_of_nonneg (cos_pos_of_mem_Ioo ht).le]
  rfl

private theorem denom_pos (hk : IsCompact K) (hi : K ∈ 𝓝 (0:ℂ)) (ht : t ∈ chartSet a) :
    0 < denom K a t := by
  rw [denom_eq K ht]
  exact (gauge_pos (absorbent_nhds_zero hi) (hk.isVonNBounded ℝ)).mpr
    (circleMap_ne_center one_ne_zero)

private theorem chart_mem (a : ℝ) : a ∈ chartSet a := by
  change a-a ∈ Ioo (-(π/2)) (π/2)
  rw [sub_self]
  exact ⟨neg_lt_zero.mpr (by positivity),by positivity⟩

private theorem chart_nhds (ht : t ∈ chartSet a) : chartSet a ∈ 𝓝 t :=
  (continuous_id'.sub continuous_const).continuousAt.preimage_mem_nhds
    (Ioo_mem_nhds ht.1 ht.2)

private theorem chart_deriv (ht : t ∈ chartSet a) :
    HasDerivAt (chart a) (1/cos (t-a)^2) t := by
  rw [← mul_one (1/cos (t-a)^2)]
  exact
    (Real.hasDerivAt_tan_of_mem_Ioo ht).comp t ((hasDerivAt_id' t).sub_const a)

private theorem chart_tendsto (ht : t ∈ chartSet a) :
    Tendsto (chart a) (𝓝[>] t) (𝓝[>] chart a t) ∧
    Tendsto (chart a) (𝓝[<] t) (𝓝[<] chart a t) := by
  constructor
  · refine tendsto_nhdsWithin_iff.mpr
      ⟨(chart_deriv ht).continuousAt.continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (chart_nhds ht)]
      with u hu hu'
    exact strictMonoOn_tan ht hu' (sub_lt_sub_right (show t < u from hu) a)
  · refine tendsto_nhdsWithin_iff.mpr
      ⟨(chart_deriv ht).continuousAt.continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (chart_nhds ht)]
      with u hu hu'
    exact strictMonoOn_tan hu' ht (sub_lt_sub_right (show u < t from hu) a)
/-- Chain rule for the squared reciprocal of the gauge in a fixed angular chart. -/
private def profileSlope (K : Set ℂ) (κ a t d : ℝ) : ℝ :=
  κ * (2 * (denom K a t)⁻¹ *
    (-(-sin (t-a) * lineGauge K a (chart a t) + cos (t-a)*(d*(1/cos (t-a)^2))) /
      (denom K a t)^2))

private theorem profile_deriv (hr : HasRadialMask K r) (hk : IsCompact K)
    (hc : Convex ℝ K) (hi : K ∈ 𝓝 (0:ℂ)) (κ : ℝ) (ht : t ∈ chartSet a)
    {d : ℝ} {S T : Set ℝ} (hmap : Tendsto (chart a) (𝓝[S] t) (𝓝[T] chart a t))
    (hF : HasDerivWithinAt (lineGauge K a) d T (chart a t)) :
    HasDerivWithinAt (fun u => κ*r u^2) (profileSlope K κ a t d) S t := by
  have hg : HasDerivWithinAt (lineGauge K a ∘ chart a) (d*(1/cos (t-a)^2)) S t :=
    HasDerivAtFilter.comp hF (chart_deriv ht).hasDerivWithinAt
      (hmap.prodMap (tendsto_pure_pure _ _))
  have hc' : HasDerivAt (fun u => cos (u-a)) (-sin (t-a)) t := by
    rw [← mul_one (-sin (t-a))]
    exact ((hasDerivAt_id' t).sub_const a).cos
  have hd := hc'.hasDerivWithinAt.fun_mul hg
  have he := ((hd.fun_inv (denom_pos hk hi ht).ne').fun_pow 2).const_mul κ
  have he' : HasDerivWithinAt (fun u => κ*((denom K a u)⁻¹)^2)
      (profileSlope K κ a t d) S t := by
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one] at he
    exact he
  have hrad (u) (hu : u ∈ chartSet a) : r u = (denom K a u)⁻¹ := by
    rw [denom_eq K hu]
    exact hr.eq_inv_gauge hk hc hi u
  refine he'.congr_of_eventuallyEq ?_ (by rw [hrad t ht])
  filter_upwards [mem_nhdsWithin_of_mem_nhds (chart_nhds ht)] with u hu
  rw [hrad u hu]

private theorem profileSlope_tendsto (hk : IsCompact K) (hc : Convex ℝ K)
    (hi : K ∈ 𝓝 (0:ℂ)) (κ a : ℝ) {S : Set ℝ} {m : ℝ → ℝ} {d : ℝ}
    (hm : Tendsto m (𝓝[S] a) (𝓝 d)) :
    Tendsto (fun t => profileSlope K κ a t (m t)) (𝓝[S] a) (𝓝 (profileSlope K κ a a d)) := by
  have hF : Continuous (lineGauge K a) := by
    apply (continuous_gauge hc hi).comp
    unfold linePoint
    fun_prop
  have ht : Tendsto (fun t => t-a) (𝓝[S] a) (𝓝 (a-a)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).sub_const a
  have hco := (continuous_cos.tendsto _).comp ht
  have hsi := (continuous_sin.tendsto _).comp ht
  have hg := ((hF.tendsto _).comp
    (chart_deriv (chart_mem a)).continuousAt.tendsto).mono_left (nhdsWithin_le_nhds (s:=S))
  have hb : Tendsto (denom K a) (𝓝[S] a) (𝓝 (denom K a a)) := hco.mul hg
  have hn := (denom_pos hk hi (chart_mem a)).ne'
  have hone : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[S] a) (𝓝 1) := tendsto_const_nhds
  have hd := (hsi.neg.mul hg).add (hco.mul
    (hm.mul (hone.div (hco.pow 2) (by simp))))
  exact (((hb.inv₀ hn).const_mul 2).mul
    (hd.neg.div (hb.pow 2) (pow_ne_zero _ hn))).const_mul κ

/-- The four one-sided slope premises for the squared profile, with the two trace
values identified independently. There is no differentiability hypothesis on the radius. -/
theorem HasRadialMask.convex_profile_traces (hr : HasRadialMask K r) (hk : IsCompact K)
    (hc : Convex ℝ K) (hi : K ∈ 𝓝 (0:ℂ)) (κ a : ℝ) :
    let s := fun t => κ*r t^2
    let m := fun t => derivWithin s (Ioi t) t
    HasDerivWithinAt s (m a) (Ioi a) a ∧
    HasDerivWithinAt s (derivWithin s (Iio a) a) (Iio a) a ∧
    Tendsto m (𝓝[>] a) (𝓝 (m a)) ∧
    Tendsto m (𝓝[<] a) (𝓝 (derivWithin s (Iio a) a)) := by
  let s := fun t => κ*r t^2
  let m := fun t => derivWithin s (Ioi t) t
  let F := lineGauge K a
  let n := fun y => derivWithin F (Ioi y) y
  let b := derivWithin F (Iio (chart a a)) (chart a a)
  have hF : ConvexOn ℝ univ F := lineGauge_convex hc hi a
  have hd (t) (ht : t ∈ chartSet a) :
      HasDerivWithinAt s (profileSlope K κ a t (n (chart a t))) (Ioi t) t :=
    profile_deriv hr hk hc hi κ ht (chart_tendsto ht).1
      (hF.hasDerivWithinAt_rightDeriv_of_mem_interior (in_line _))
  have he (t) (ht : t ∈ chartSet a) :
      m t = profileSlope K κ a t (n (chart a t)) :=
    (hd t ht).derivWithin (uniqueDiffWithinAt_Ioi t)
  have hl : HasDerivWithinAt s (profileSlope K κ a a b) (Iio a) a :=
    profile_deriv hr hk hc hi κ (chart_mem a) (chart_tendsto (chart_mem a)).2
      (hF.hasDerivWithinAt_leftDeriv_of_mem_interior (in_line _))
  have hel := hl.derivWithin (uniqueDiffWithinAt_Iio a)
  obtain ⟨hR,hL⟩ := convex_rightDeriv_traces hF (chart a a)
  obtain ⟨htR,htL⟩ := chart_tendsto (chart_mem a)
  have heq (S : Set ℝ) :
      (fun t => profileSlope K κ a t ((n ∘ chart a) t)) =ᶠ[𝓝[S] a] m := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (chart_nhds (chart_mem a))]
      with t ht using (he t ht).symm
  change HasDerivWithinAt s (m a) (Ioi a) a ∧
    HasDerivWithinAt s (derivWithin s (Iio a) a) (Iio a) a ∧
    Tendsto m (𝓝[>] a) (𝓝 (m a)) ∧ Tendsto m (𝓝[<] a) (𝓝 (derivWithin s (Iio a) a))
  rw [he a (chart_mem a),hel]
  exact ⟨hd a (chart_mem a),hl,
    (profileSlope_tendsto hk hc hi κ a (hR.comp htR)).congr' (heq _),
    (profileSlope_tendsto hk hc hi κ a (hL.comp htL)).congr' (heq _)⟩

#print axioms convex_rightDeriv_bounds
#print axioms convex_rightDeriv_traces
#print axioms HasRadialMask.nhds_zero_of_lower
#print axioms HasRadialMask.eq_inv_gauge
#print axioms HasRadialMask.convex_profile_traces
end Wigner.Oval
end
