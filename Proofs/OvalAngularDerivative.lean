module
public import OvalAngularOffset

@[expose] public section

/-! Differentiate the Cauchy integral with simultaneous translation of
the quotient f/(v-w). Its integral is unchanged and its derivative cancels
the term with a squared denominator. -/
noncomputable section
namespace Wigner.Oval
open Real MeasureTheory Set Filter Topology Wigner.Fock
open scoped NNReal Pointwise

variable {v f g : ℝ → ℂ} {M L : ℝ≥0} {w : ℂ}

private theorem angular_quotient_lipschitz
    (hv : LipschitzWith M v) (hp : Function.Periodic v (2*π))
    (hf : LipschitzWith L f) (hq : Function.Periodic f (2*π)) (hw : w ∉ range v) :
    ∃ N, LipschitzWith N (fun t => f t / (v t - w)) := by
  let p := fun t => (v t, f t)
  let F := fun q : ℂ × ℂ => q.2 / (q.1 - w)
  have hpp : Function.Periodic p (2*π) := by intro t; simp only [p,hp t,hq t]
  have hlp : LipschitzWith (max M L) p := hv.prodMk hf
  have hlF : LocallyLipschitzOn (range p) F := by
    rintro _ ⟨t,rfl⟩
    have h : ContDiffAt ℂ 1 F (p t) :=
      contDiffAt_snd.div (contDiffAt_fst.sub contDiffAt_const)
        (sub_ne_zero.mpr (fun he => hw ⟨t,he⟩))
    obtain ⟨N,A,hA,hN⟩ := h.exists_lipschitzOnWith
    exact ⟨N,A,nhdsWithin_le_nhds hA,hN⟩
  obtain ⟨N,hN⟩ := hlF.exists_lipschitzOnWith_of_compact
    (hpp.compact_of_continuous (by positivity) hlp.continuous)
  have hl := lipschitzOnWith_univ.mp
    (hN.comp hlp.lipschitzOnWith (fun t _ => mem_range_self t))
  exact ⟨_, hl⟩

private theorem angular_cauchy_shift_deriv {t : ℝ} (hv : DifferentiableAt ℝ v t)
    (hf : HasDerivAt f (g t) t) (hw : v t - w ≠ 0) :
    HasDerivAt (fun h : ℝ => f t * deriv v t / (v t - (w+h)) + f (t+h) / (v (t+h)-w))
      (g t / (v t-w)) 0 := by
  have hs : HasDerivAt (fun h : ℝ => t+h) 1 0 := (hasDerivAt_id' _).const_add t
  have h1 := (hasDerivAt_const (0:ℝ) (f t * deriv v t)).fun_div
    ((((hasDerivAt_id' (0:ℝ)).ofReal_comp).const_add w).const_sub (v t)) (by simpa using hw)
  have h2 := (hf.fun_div (hv.hasDerivAt.sub_const w) hw).scomp_of_eq 0 hs (add_zero t).symm
  have h := h1.fun_add h2
  simp only [Complex.ofReal_zero,Complex.ofReal_one,add_zero,zero_mul,
    mul_neg,mul_one,sub_neg_eq_add,zero_add,one_smul] at h
  convert h using 1
  · rfl
  field_simp
  ring

/-- The derivative away from the curve, with the derivative transferred to
the boundary density by periodic integration by parts. -/
theorem angularCauchy_deriv (hv : LipschitzWith M v) (hp : Function.Periodic v (2*π))
    (hdv : ∀ᵐ t, DifferentiableAt ℝ v t) (hf : LipschitzWith L f)
    (hq : Function.Periodic f (2*π)) (hg : Measurable g)
    (hdf : ∀ᵐ t, HasDerivAt f (g t) t) (hw : w ∉ range v) :
    deriv (angularCauchy v f) w =
      (2*π*Complex.I)⁻¹ * ∫ t in -π..π, g t / (v t - w) := by
  let Q := fun t => f t / (v t-w)
  let G := fun (h : ℝ) (t : ℝ) => f t * deriv v t / (v t-(w+h))
  let H := fun (h : ℝ) (t : ℝ) => G h t + Q (t+h)
  obtain ⟨N,hN⟩ := angular_quotient_lipschitz hv hp hf hq hw
  have hP : Function.Periodic Q (2*π) := by intro t; simp only [Q,hp t,hq t]
  have hc (h : ℝ) : Continuous (fun t => Q (t+h)) :=
    hN.continuous.comp (continuous_id'.add continuous_const)
  obtain ⟨B,hB⟩ := (hq.compact_of_continuous (by positivity) hf.continuous).isBounded.exists_norm_le
  have hB0 := (norm_nonneg _).trans (hB _ (mem_range_self 0))
  have ho := (hp.compact_of_continuous (by positivity) hv.continuous).isClosed.isOpen_compl
  obtain ⟨r,hr,hr'⟩ := Metric.isOpen_iff.mp ho w hw
  let T := Metric.ball (0:ℝ) (r/2)
  have hT : T ∈ 𝓝 (0:ℝ) := Metric.ball_mem_nhds _ (by positivity)
  have hsep (t : ℝ) {h : ℝ} (hh : h ∈ T) : r/2 ≤ ‖v t - (w+h)‖ := by
    have htw : r ≤ dist (v t) w :=
      le_of_not_gt (fun h => hr' (Metric.mem_ball.mpr h) (mem_range_self t))
    have he : dist (w+h) w = dist h 0 := by simp [dist_eq_norm]
    rw [← dist_eq_norm]
    linarith [dist_triangle (v t) (w+h) w, Metric.mem_ball.mp hh]
  have hne (t : ℝ) {h : ℝ} (hh : h ∈ T) : v t - (w+h) ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hsep t hh))
  have hi {h} (hh : h ∈ T) : IntervalIntegrable (G h) volume (-π) π := by
    have hi' : IntervalIntegrable (deriv v) volume (-π) π :=
      (intervalIntegrable_const (c := (M:ℝ))).mono_fun' (measurable_deriv v).aestronglyMeasurable
        (Eventually.of_forall (fun _ => norm_deriv_le_of_lipschitz hv))
    have hu : Continuous (fun t => (v t-(w+h))⁻¹) :=
      (hv.continuous.sub continuous_const).inv₀ (fun t => hne t hh)
    simpa only [G,div_eq_mul_inv] using (hi'.continuousOn_mul hf.continuous.continuousOn).mul_continuousOn
      hu.continuousOn
  let D := B*M/((r/2)*(r/2)) + (N:ℝ)
  have hLip (t) : LipschitzOnWith (nnabs D) (fun x => H x t) T := by
    rw [lipschitzOnWith_iff_norm_sub_le]
    intro x hx y hy
    have hxy : G x t - G y t = f t * deriv v t * ↑(x-y) /
        ((v t - (w+x)) * (v t - (w+y))) := by
      unfold G
      rw [div_sub_div _ _ (hne t hx) (hne t hy),Complex.ofReal_sub]
      ring
    unfold H
    rw [add_sub_add_comm, Real.coe_nnabs,abs_of_nonneg (show 0 ≤ D by unfold D; positivity)]
    refine (norm_add_le _ _).trans ?_
    unfold D
    rw [add_mul]
    refine add_le_add ?_ (by simpa [Q] using hN.norm_sub_le (t+x) (t+y))
    rw [hxy,norm_div,norm_mul,norm_mul,Complex.norm_real,norm_mul,div_mul_eq_mul_div]
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_right (mul_le_mul (hB _ (mem_range_self t))
        (norm_deriv_le_of_lipschitz hv) (norm_nonneg _) hB0) (norm_nonneg _))
      (by positivity) (mul_le_mul (hsep t hx) (hsep t hy) (by positivity) (norm_nonneg _))
  have hD : ∀ᵐ t, t ∈ uIoc (-π) π →
      HasDerivAt (fun h => H h t) (g t / (v t-w)) 0 := by
    filter_upwards [hdv,hdf] with t ht ht' _
    exact angular_cauchy_shift_deriv ht ht' (sub_ne_zero.mpr (fun h => hw ⟨t,h⟩))
  have h := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_lip
    (bound := fun _ => D) hT (F := H) (F' := fun t => g t / (v t-w))
    (by
      filter_upwards [hT] with x hx
      exact (intervalIntegrable_iff.mp ((hi hx).add ((hc x).intervalIntegrable _ _))).aestronglyMeasurable)
    ((hi (mem_of_mem_nhds hT)).add ((hc _).intervalIntegrable _ _))
    (hg.div (hv.continuous.measurable.sub_const _)).aestronglyMeasurable
    (Eventually.of_forall (fun t _ => hLip t)) intervalIntegrable_const hD).2
  let J := fun x : ℝ => ∫ t in -π..π, G x t
  have hJ : HasDerivAt J (∫ t in -π..π, g t / (v t-w)) 0 := by
    apply (h.sub_const (∫ t in -π..π, Q t)).congr_of_eventuallyEq
    filter_upwards [hT] with x hx
    have he := hP.intervalIntegral_add_eq (-π+x) (-π)
    rw [show -π+x+2*π = π+x by ring, show -π+2*π = π by ring,
      ← intervalIntegral.integral_comp_add_right] at he
    unfold J H
    rw [intervalIntegral.integral_add (hi hx) ((hc _).intervalIntegrable _ _),he,add_sub_cancel_right]
  have hA := (angularCauchy_analyticOnNhd hv hp hf.continuous _ hw).differentiableAt.hasDerivAt
  have hα := hA.comp_of_eq 0 (((hasDerivAt_id' (0:ℝ)).ofReal_comp).const_add w) (by simp)
  simpa only [Complex.ofReal_one,mul_one] using
    hα.unique (hJ.const_mul (2*π*Complex.I)⁻¹)

#print axioms angularCauchy_deriv
end Wigner.Oval
end
