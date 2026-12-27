module
public import OvalFrontierArcs
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
Directed endpoint data from ordinary regular analytic frontier arcs.
An extremal normal component is stationary, with the correct sign of
its second derivative. Nonzero Cartesian turning forces strictness.
Reversing a local parameter when necessary fixes transverse orientation.
-/

noncomputable section
namespace Wigner.Oval
open Real Set Filter Topology Wigner.Fock
open scoped ComplexConjugate

variable {K : Set ℂ} {P : PlaneArc} {t r σ : ℝ}

private theorem second_nonpos {f g : ℝ → ℝ} {d : ℝ}
    (hmax : IsLocalMax f r) (hder : ∀ᶠ u in 𝓝 r, HasDerivAt f (g u) u)
    (hg : HasDerivAt g d r) : d ≤ 0 := by
  have hz := hmax.hasDerivAt_eq_zero hder.self_of_nhds
  by_contra! hpos
  have hlim := (hasDerivAt_iff_tendsto_slope_left_right.mp hg).2
  have h : ∀ᶠ u in 𝓝[>] r, 0 < g u ∧ HasDerivAt f (g u) u ∧ f u ≤ f r := by
    have hm : ∀ᶠ u in 𝓝 r, f u ≤ f r := hmax
    filter_upwards [hlim.eventually (lt_mem_nhds hpos),self_mem_nhdsWithin,
      hder.filter_mono nhdsWithin_le_nhds,hm.filter_mono nhdsWithin_le_nhds] with u hu hru hd hm'
    rw [slope_def_field,hz,sub_zero] at hu
    exact ⟨(div_pos_iff_of_pos_right (sub_pos.mpr (show r < u from hru))).mp hu,hd,hm'⟩
  obtain ⟨b,hb,hs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h
  have hb' : r < b := hb
  have hc : ContinuousOn f (Icc r b) := by
    intro a ha
    rcases ha.1.eq_or_lt with he | hlt
    · subst a
      exact hder.self_of_nhds.continuousAt.continuousWithinAt
    exact (hs ⟨hlt,ha.2⟩).2.1.continuousAt.continuousWithinAt
  have hmono := strictMonoOn_of_deriv_pos (convex_Icc _ _) hc (by
    rw [interior_Icc]
    intro a ha
    have hh := hs ⟨ha.1,ha.2.le⟩
    rw [hh.2.1.deriv]
    exact hh.1)
  exact (hmono (left_mem_Icc.mpr hb'.le) (right_mem_Icc.mpr hb'.le) hb').not_ge
    (hs ⟨hb',le_rfl⟩).2.2

private theorem complex_maximum_jet {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f r) (hr : ∀ᶠ u : ℝ in 𝓝 r, (f u).im = 0)
    (hm : IsLocalMax (fun u : ℝ => (f u).re) r) :
    deriv f r = 0 ∧ ∃ d : ℝ, 0 ≤ d ∧ deriv (deriv f) r = -(d:ℂ) := by
  have ha : ∀ᶠ u : ℝ in 𝓝 r, AnalyticAt ℂ f u :=
    Complex.continuous_ofReal.continuousAt.eventually hf.eventually_analyticAt
  have he : ∀ᶠ u : ℝ in 𝓝 r, (deriv f u).im = 0 := by
    filter_upwards [ha,eventually_eventually_nhds.mpr hr] with u hu hu'
    exact Complex.conj_eq_iff_im.mp (Complex.conj_eq_iff_re.mpr (real_trace_deriv hu hu'))
  have hsign := second_nonpos (g := fun u : ℝ => (deriv f u).re) hm
    (ha.mono fun _ hu => hu.differentiableAt.hasDerivAt.real_of_complex)
    hf.deriv.differentiableAt.hasDerivAt.real_of_complex
  refine ⟨?_, -(deriv (deriv f) r).re, neg_nonneg.mpr hsign, ?_⟩
  · rw [← real_trace_deriv hf hr, hm.hasDerivAt_eq_zero hf.differentiableAt.hasDerivAt.real_of_complex,
      Complex.ofReal_zero]
  · rw [Complex.ofReal_neg,neg_neg,real_trace_deriv hf.deriv he]

def PlaneArc.reverseParam (P : PlaneArc) : PlaneArc :=
  ⟨fun z => P.x (-z),fun z => P.y (-z)⟩

private theorem second_reverse (f : ℂ → ℂ) (z : ℂ) :
    deriv (deriv (fun w => f (-w))) (-z) = deriv (deriv f) z := by
  have he : deriv (fun w => f (-w)) = -(fun w => deriv f (-w)) :=
    funext (deriv_comp_neg f)
  rw [he,deriv.neg,deriv_comp_neg,neg_neg,neg_neg]

theorem PlaneArc.turningDet_reverse (P : PlaneArc) (z : ℂ) :
    P.reverseParam.turningDet (-z) = -P.turningDet z := by
  unfold turningDet reverseParam
  simp only [second_reverse, deriv_comp_neg, neg_neg]
  ring

theorem PlaneArc.RegularAt.reverseParam (h : P.RegularAt K r) :
    P.reverseParam.RegularAt K (-r) := by
  have ht : Tendsto (fun u : ℝ => -u) (𝓝 (-r)) (𝓝 r) := by
    simpa using (continuous_neg.tendsto (-r))
  constructor
  · exact (show AnalyticAt ℂ P.x (-((-r:ℝ):ℂ)) by simp [h.ax]).fun_comp analyticAt_id.fun_neg
  · exact (show AnalyticAt ℂ P.y (-((-r:ℝ):ℂ)) by simp [h.ay]).fun_comp analyticAt_id.fun_neg
  · filter_upwards [ht.eventually h.trace] with u hu
    simpa [PlaneArc.reverseParam] using hu
  · filter_upwards [ht.eventually h.boundary] with u hu
    simpa [point,PlaneArc.reverseParam] using hu
  · simpa [PlaneArc.reverseParam,deriv_comp_neg] using h.regular

private theorem normal_second_jet {C S : ℂ} (hx : AnalyticAt ℂ P.x r) (hy : AnalyticAt ℂ P.y r) :
    let f := fun z => C * P.x z + S * P.y z
    deriv f r = C * deriv P.x r + S * deriv P.y r ∧
    deriv (deriv f) r = C * deriv (deriv P.x) r + S * deriv (deriv P.y) r := by
  intro f
  have he : deriv f =ᶠ[𝓝 (r:ℂ)] fun z => C * deriv P.x z + S * deriv P.y z := by
    filter_upwards [hx.eventually_analyticAt,hy.eventually_analyticAt] with z h₁ h₂
    exact ((h₁.differentiableAt.hasDerivAt.const_mul C).add
      (h₂.differentiableAt.hasDerivAt.const_mul S)).deriv
  exact ⟨he.self_of_nhds,he.deriv_eq.trans
    ((hx.deriv.differentiableAt.hasDerivAt.const_mul C).add
      (hy.deriv.differentiableAt.hasDerivAt.const_mul S)).deriv⟩

private theorem signed_turning (C S a b d e v : ℂ) (h : C^2 + S^2 = 1)
    (hn : C*a + S*b = 0) :
    v * (a*e-b*d) = -(v*C*d+v*S*e) * (C*b-S*a) := by
  linear_combination v*(C*e-S*d)*hn - v*(a*e-b*d)*h

/-- At an extremum of a signed projection, the signed determinant is
positive inward acceleration times signed transverse speed. -/
theorem PlaneArc.RegularAt.support_jet (h : P.RegularAt K r) (hσ : σ ≠ 0)
    (hturn : P.turningDet r ≠ 0)
    (hs : IsLocalMax (fun v : ℝ => σ * P.normalR t v) r) :
    ∃ d b : ℝ, 0 < d ∧ b ≠ 0 ∧
      Complex.cos t * deriv P.x r + Complex.sin t * deriv P.y r = 0 ∧
      Complex.cos t * deriv P.y r - Complex.sin t * deriv P.x r = b ∧
      (σ:ℂ) * P.turningDet r = (d:ℂ) * b := by
  let C := Complex.cos (t:ℂ)
  let S := Complex.sin (t:ℂ)
  let f := fun z => (σ:ℂ)*C * P.x z + (σ:ℂ)*S * P.y z
  have ha : AnalyticAt ℂ f r :=
    (analyticAt_const.fun_mul h.ax).fun_add (analyticAt_const.fun_mul h.ay)
  have hr : ∀ᶠ v : ℝ in 𝓝 r, (f v).im = 0 := by
    filter_upwards [h.trace] with v hv
    simp [f,C,S,← Complex.ofReal_cos,← Complex.ofReal_sin,hv.1,hv.2]
  have hm : IsLocalMax (fun v : ℝ => (f v).re) r := by
    have he (v : ℝ) : (f v).re = σ * P.normalR t v := by
      simp [f,C,S,← Complex.ofReal_cos,← Complex.ofReal_sin,normalR]
      ring
    simp_rw [he]
    exact hs
  obtain ⟨hz,d,hd,hdd⟩ := complex_maximum_jet ha hr hm
  obtain ⟨e₁,e₂⟩ := normal_second_jet (C := (σ:ℂ)*C) (S := (σ:ℂ)*S) h.ax h.ay
  have hn : C * deriv P.x r + S * deriv P.y r = 0 := by
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hσ)
    rw [mul_zero,mul_add,← mul_assoc,← mul_assoc,← e₁]
    exact hz
  let T := C * deriv P.y r - S * deriv P.x r
  have hT : (T.re:ℂ) = T := by
    have hx := real_trace_deriv h.ax (h.trace.mono fun _ hu => hu.1)
    have hy := real_trace_deriv h.ay (h.trace.mono fun _ hu => hu.2)
    exact Complex.conj_eq_iff_re.mp (by
      unfold T C S
      simp only [map_sub,map_mul,← Complex.ofReal_cos,← Complex.ofReal_sin,Complex.conj_ofReal,
        Complex.conj_eq_iff_re.mpr hx,Complex.conj_eq_iff_re.mpr hy])
  have he : (σ:ℂ) * P.turningDet r = (d:ℂ) * (T.re:ℂ) := by
    rw [turningDet, signed_turning C S _ _ _ _ _ (Complex.cos_sq_add_sin_sq _) hn,
      ← e₂,hdd,neg_neg,hT]
  have hne := mul_ne_zero (Complex.ofReal_ne_zero.mpr hσ) hturn
  rw [he] at hne
  exact ⟨d,T.re,hd.lt_of_ne (Complex.ofReal_ne_zero.mp (left_ne_zero_of_mul hne)).symm,
    Complex.ofReal_ne_zero.mp (right_ne_zero_of_mul hne),hn,hT.symm,he⟩

theorem PlaneArc.RegularAt.normal_point (h : P.RegularAt K r) (t : ℝ) :
    P.normal t r = (lineProjection t (P.point r) : ℂ) := by
  have hreal := h.trace.self_of_nhds
  simp [normal, lineProjection, point, coordinate, hreal.1, hreal.2,
    Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hreal.1),
    Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hreal.2), mul_comm]

private theorem contact_turning {v d b : ℝ} {D : ℂ} (hb : b ≠ 0)
    (he : (v : ℂ) * D = (d:ℂ) * b) :
    (v : ℂ) * D = ((d/b^2 * b^3 : ℝ) : ℂ) := by
  rw [he,← Complex.ofReal_mul]
  congr 1
  field_simp

/-- Choose the positive transverse orientation and recover a positive
curvature directly from the nonvanishing turning determinant. -/
theorem PlaneArc.RegularAt.support_contact (h : P.RegularAt K r) (hσ : σ ≠ 0)
    (hturn : P.turningDet r ≠ 0)
    (hs : IsLocalMax (fun v : ℝ => σ * P.normalR t v) r) :
    ∃ (Q : PlaneArc) (q κ b : ℝ), Q.Contact σ t q κ b ∧ Q.RealTrace q ∧
      (∀ᶠ u : ℝ in 𝓝 q, Q.point u ∈ frontier K) ∧
      Q.normal t q = (lineProjection t (P.point r) : ℂ) := by
  obtain ⟨d,b,hd,hb,hn,hb',he⟩ := h.support_jet hσ hturn hs
  rcases lt_or_gt_of_ne hb with hbneg | hbpos
  · have hrev := h.reverseParam
    have hbpos : 0 < -b := neg_pos.mpr hbneg
    refine ⟨P.reverseParam,-r,d/(-b)^2,-b,
      ⟨hrev.ax,hrev.ay,by positivity,hbpos,?_,?_,?_⟩,
      hrev.trace,hrev.boundary,?_⟩
    · simp only [PlaneArc.reverseParam, Complex.ofReal_neg,deriv_comp_neg,neg_neg,mul_neg,
        ← neg_add,hn,neg_zero]
    · simp only [PlaneArc.reverseParam, Complex.ofReal_neg,deriv_comp_neg,neg_neg,mul_neg]
      rw [← hb']
      ring
    · apply contact_turning hbpos.ne'
      rw [Complex.ofReal_neg,turningDet_reverse,mul_neg,he,Complex.ofReal_neg,mul_neg]
    · simpa only [PlaneArc.reverseParam, normal, Complex.ofReal_neg,neg_neg] using h.normal_point t
  · exact ⟨P,r,d/b^2,b,⟨h.ax,h.ay,by positivity,hbpos,hn,hb',contact_turning hb he⟩,
      h.trace,h.boundary,h.normal_point t⟩

#print axioms PlaneArc.RegularAt.support_jet
#print axioms PlaneArc.RegularAt.support_contact

/-- For each direction the two physical germs follow from ordinary
regular frontier data and nonzero turning. Neither contact points nor
directed arc data are supplied. -/
theorem exists_endpointGerms_of_regular_frontier
    (hk : IsCompact K) (hs : StrictConvex ℝ K) (hint : (interior K).Nonempty)
    (harc : ∀ z ∈ frontier K, ∃ (P : PlaneArc) (r : ℝ),
      P.RegularAt K r ∧ P.point r = z ∧ P.turningDet r ≠ 0)
    (t : ℝ) :
    ∃ (A B : ℂ → ℂ) (g h : ℂ → ℂ → ℂ) (k l w : ℝ),
      AnalyticAt ℂ A t ∧ AnalyticAt ℂ B t ∧ 0 < k ∧ 0 < l ∧ 0 < w ∧ B t - A t = w ∧
      (∀ᶠ s : ℝ in 𝓝 t, (A s).im = 0 ∧ (B s).im = 0 ∧ (A s).re < (B s).re ∧
        lineProjection s '' K = Icc (A s).re (B s).re) ∧
      EndpointGerm K A B A g t l w ∧ EndpointGerm K A B B h t k w := by
  have hp := projection_interval hk hs.convex (hint.mono interior_subset) t
  obtain ⟨_,_,hd,_,hwidth⟩ := projection_widths hk hint
  let w := projectionUpper K t - projectionLower K t
  have hw : 0 < w := hd.trans_le (hwidth t).1
  obtain ⟨z,hz,y,hy,hzl,hyu⟩ := exists_projection_contacts hp (sub_pos.mp hw).le
  obtain ⟨P,r,hP,hPr,hPt⟩ := harc _ hy
  obtain ⟨Q,q,hQ,hQq,hQt⟩ := harc _ hz
  have hproj (X : PlaneArc) (v : ℝ) : X.normalR t v = lineProjection t (X.point v) := by
    rw [← X.ray_normal_transverse t v,lineProjection_ray]
  have hmax : IsLocalMax (fun v : ℝ => 1 * P.normalR t v) r := by
    filter_upwards [hP.boundary] with v hv
    simp only [one_mul,hproj,hPr,hyu]
    exact (hp.subset (mem_image_of_mem _ (hk.isClosed.frontier_subset hv))).2
  have hmin : IsLocalMax (fun v : ℝ => -1 * Q.normalR t v) q := by
    filter_upwards [hQ.boundary] with v hv
    simp only [neg_one_mul,hproj,hQq,hzl,neg_le_neg_iff]
    exact (hp.subset (mem_image_of_mem _ (hk.isClosed.frontier_subset hv))).1
  obtain ⟨U,p,k,b,hU,hUr,hUb,hUn⟩ := hP.support_contact one_ne_zero hPt hmax
  obtain ⟨V,a,l,d,hV,hVr,hVb,hVn⟩ := hQ.support_contact (neg_ne_zero.mpr one_ne_zero) hQt hmin
  rw [Complex.ofReal_one] at hU
  rw [Complex.ofReal_neg, Complex.ofReal_one] at hV
  have hgap : U.normal t p - V.normal t a = (w:ℂ) := by
    rw [hUn,hVn,hPr,hQq,hyu,hzl,← Complex.ofReal_sub]
  obtain ⟨A,B,g,h,hA,hB,_,_,hAB,he,ha,hb⟩ :=
    exists_physicalEndpointGerms hk.isClosed hs hU hV hUr hVr hUb hVb hw hgap
  exact ⟨A,B,g,h,k,l,w,hA,hB,hU.curvature,hV.curvature,hw,hAB,he,ha,hb⟩

#print axioms exists_endpointGerms_of_regular_frontier
end Wigner.Oval
