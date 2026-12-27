module
public import OpposingCenterOperators
public import OpposingSmallNormalize

@[expose] public section

/-! Gaussian packets for the physical caustic. The exact Gram formula
supplies both the uniform oscillatory estimate and continuity as vectors
in L². The variable r is the inverse square of the dilation length. -/
noncomputable section
namespace Flandrin.OpposingCenter.Pure
open MeasureTheory Set Filter Real GaussianFourier OpposingCutoff
open scoped Topology ComplexConjugate RealInnerProductSpace

variable {V T : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [TopologicalSpace T] {r s : ℝ}

def packet (r a : ℝ) (w x : V) : ℂ := (r:ℂ) * gaussian r a w x

theorem packet_mem (hr : 0 < r) (a : ℝ) (w : V) : MemLp (packet r a w) 2 := by
  apply MemLp.const_mul
  have hc : Continuous (gaussian r a w) := by unfold gaussian; fun_prop
  refine (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2 ?_
  refine (gaussian_integrable (show 0 < r+r by positivity) (0:ℝ) w).norm.congr
    (ae_of_all _ fun x => ?_)
  simp only [norm_gaussian,sq,← Real.exp_add]
  congr 1; ring

def vec (r a : ℝ) (w : V) : Lp ℂ 2 (volume : Measure V) :=
  if h : 0 < r then (packet_mem h a w).toLp _ else 0

theorem vec_ae (hr : 0 < r) (a : ℝ) (w : V) :
    vec r a w =ᵐ[volume] packet r a w := by
  rw [vec, dite_eq_left hr]; exact (packet_mem hr a w).coeFn_toLp

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem packet_gram (r s a b : ℝ) (w z x : V) :
    inner ℂ (packet r a w x) (packet s b z x) =
      ((r*s:ℝ):ℂ) * gaussian (r+s) (b-a) (z-w) x := by
  simp only [packet,gaussian_eq, RCLike.inner_apply, map_mul,
    Complex.conj_ofReal, conj_wave, inner_sub_left]
  rw [show (b-a)*‖x‖^2+(⟪z,x⟫-⟪w,x⟫) = -(a*‖x‖^2+⟪w,x⟫)+(b*‖x‖^2+⟪z,x⟫) by ring,
    wave_add (-(a*‖x‖^2+⟪w,x⟫)), show -(r+s)*‖x‖^2 = -r*‖x‖^2 + -s*‖x‖^2 by ring,
    Real.exp_add]
  push_cast; ring

theorem vec_gram (hr : 0 < r) (hs : 0 < s) (a b : ℝ) (w z : V) :
    inner ℂ (vec r a w) (vec s b z) =
      ((r*s:ℝ):ℂ) * ∫ x, gaussian (r+s) (b-a) (z-w) x := by
  rw [L2.inner_def, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [vec_ae hr a w,vec_ae hs b z] with x hx hy
  rw [hx,hy,packet_gram]

def gram (r s a b : ℝ) (w z : V) : ℂ :=
  let d := (↑(r+s) : ℂ) - ↑(b-a) * Complex.I
  ((r*s:ℝ):ℂ) * ((π/d)^2 * Complex.exp (Complex.I^2 * (↑‖z-w‖:ℂ)^2 / (4*d)))

theorem vec_gram_eq (hd : Module.finrank ℝ V = 4)
    (hr : 0 < r) (hs : 0 < s) (a b : ℝ) (w z : V) :
    inner ℂ (vec r a w) (vec s b z) = gram r s a b w z := by
  rw [vec_gram hr hs]
  have h : 0 < ((↑(r+s):ℂ) - ↑(b-a)*Complex.I).re := by rw [gaussian_re]; positivity
  unfold gaussian gram
  rw [integral_cexp_neg_mul_sq_norm_add h, hd, show (↑(4:ℕ)/2:ℂ) = (2:ℂ) by norm_num,
    Complex.cpow_ofNat]

theorem vec_bound (hd : Module.finrank ℝ V = 4)
    (hr : 0 < r) (hs : 0 < s) (a b : ℝ) (w z : V) :
    ‖inner ℂ (vec r a w) (vec s b z)‖ ≤ (r*s) * (π^2/((r+s)^2+(b-a)^2)) := by
  rw [vec_gram hr hs,norm_mul,Complex.norm_of_nonneg (by positivity : 0 ≤ r*s)]
  exact mul_le_mul_of_nonneg_left (gaussian_bound hd (add_pos hr hs) _ _) (by positivity)

theorem vec_decay (hd : Module.finrank ℝ V = 4)
    (hr : 0 < r) (hs : 0 < s) (a b : ℝ) (w z : V) :
    ‖inner ℂ (vec r a w) (vec s b z)‖ ≤ (s/r) * ((13*π^2/6)/(1+|b-a|/r)^2) := by
  have h : (r+|b-a|)^2 ≤ 2*((r+s)^2+(b-a)^2) := by
    nlinarith only [sq_nonneg (r-|b-a|), sq_abs (b-a), mul_nonneg hr.le hs.le, sq_nonneg s]
  refine (vec_bound hd hr hs a b w z).trans ?_
  rw [show 1+|b-a|/r=(r+|b-a|)/r by field_simp]
  field_simp
  nlinarith only [h, sq_nonneg (r+s), sq_nonneg (b-a)]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem gram_continuous {r s a b : T → ℝ} {w z : T → V}
    (hr : Continuous r) (hs : Continuous s) (ha : Continuous a) (hb : Continuous b)
    (hw : Continuous w) (hz : Continuous z) (hr₀ : ∀ t, 0 < r t) (hs₀ : ∀ t, 0 < s t) :
    Continuous (fun t => gram (r t) (s t) (a t) (b t) (w t) (z t)) := by
  have hne (t : T) : ((↑(r t+s t):ℂ) - ↑(b t-a t)*Complex.I) ≠ 0 := by
    have h : 0 < ((↑(r t+s t):ℂ) - ↑(b t-a t)*Complex.I).re := by
      rw [gaussian_re]; exact add_pos (hr₀ t) (hs₀ t)
    intro he; rw [he] at h; simp at h
  simp only [gram]
  fun_prop (disch:=intro t; first | exact hne t | exact mul_ne_zero (by norm_num) (hne t))

theorem vec_continuous (hd : Module.finrank ℝ V = 4) {r a : T → ℝ} {w : T → V}
    (hr : Continuous r) (ha : Continuous a) (hw : Continuous w) (hr₀ : ∀ t, 0 < r t) :
    Continuous (fun t => vec (r t) (a t) (w t)) := by
  have h (t : T) : ‖vec (r t) (a t) (w t)‖ ^ 2 =
      (gram (r t) (r t) (a t) (a t) (w t) (w t)).re := by
    rw [← vec_gram_eq hd (hr₀ t) (hr₀ t),inner_self_eq_norm_sq_to_K]
    change _ = (((‖vec (r t) (a t) (w t)‖:ℝ):ℂ)^2).re
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have hg := gram_continuous hr hr ha ha hw hw hr₀ hr₀
  have hi := gram_continuous (hr.comp (continuous_fst (Y:=T))) (hr.comp continuous_snd)
    (ha.comp continuous_fst) (ha.comp continuous_snd) (hw.comp continuous_fst)
    (hw.comp continuous_snd) (fun t => hr₀ t.1) (fun t => hr₀ t.2)
  apply continuous_iff_continuous_dist.2
  have hd' : Continuous (fun t : T × T =>
      dist (vec (r t.1) (a t.1) (w t.1)) (vec (r t.2) (a t.2) (w t.2)) ^ 2) := by
    simp only [dist_eq_norm,norm_sub_sq (𝕜:=ℂ),h,vec_gram_eq hd (hr₀ _) (hr₀ _)]
    exact ((hg.comp continuous_fst).re.sub (continuous_const.mul hi.re)).add (hg.comp continuous_snd).re
  simpa only [Real.sqrt_sq (dist_nonneg)] using hd'.sqrt

theorem vec_continuousOn (hd : Module.finrank ℝ V = 4) {r a : T → ℝ} {w : T → V} {S : Set T}
    (hr : ContinuousOn r S) (ha : ContinuousOn a S) (hw : ContinuousOn w S)
    (hr₀ : ∀ t ∈ S, 0 < r t) :
    ContinuousOn (fun t => vec (r t) (a t) (w t)) S := by
  rw [continuousOn_iff_continuous_domRestrict] at *
  exact vec_continuous hd hr ha hw (fun t => hr₀ t t.2)

theorem vec_mem (hd : Module.finrank ℝ V = 4) {r a : ℝ → ℝ} {w : ℝ → V}
    {S : Set ℝ} (hS : IsCompact S) (hr : ContinuousOn r S) (ha : ContinuousOn a S)
    (hw : ContinuousOn w S) (hr₀ : ∀ t ∈ S, 0 < r t) :
    MemLp (S.indicator fun t => vec (r t) (a t) (w t)) 2 := by
  have h := vec_continuousOn hd hr ha hw hr₀
  rw [memLp_indicator_iff_restrict hS.measurableSet.nullMeasurableSet]
  exact (memLp_two_iff_integrable_sq_norm (h.aestronglyMeasurable hS.measurableSet)).mpr
    ((h.norm.pow 2).integrableOn_compact hS)

end Flandrin.OpposingCenter.Pure
