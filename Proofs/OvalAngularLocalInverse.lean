module
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import OvalAngularCoordinateDerivative

@[expose] public section

/-! A local inverse on the upper side of a straight boundary.
The extension below the boundary is the limiting real linear map. -/
noncomputable section
namespace Wigner.Oval
open Real Set Filter Topology Metric
open scoped NNReal

variable {a r : ℝ} {P : ℂ → ℂ} {c : ℝ≥0}

private theorem upper_vertical_estimate
    (hL : LipschitzOnWith c P (ball (a:ℂ) r ∩ {z : ℂ | 0 < z.im}))
    {z : ℂ} (hz : z ∈ ball (a:ℂ) r) (him : 0 < z.im)
    (hc : ContinuousAt P ↑z.re) (he : P ↑z.re = 0) :
    ‖P z‖ ≤ c * z.im := by
  have hproj : (↑z.re : ℂ) ∈ ball (a:ℂ) r := by
    rw [mem_ball,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    rw [mem_ball,dist_eq_norm] at hz
    exact lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm (z-a)) hz
  let w := fun t : ℝ => (↑z.re : ℂ) + t * Complex.I
  have hw : Tendsto w (𝓝[>] 0) (𝓝 (↑z.re : ℂ)) := by
    have hw' := (show Continuous w by unfold w; fun_prop).tendsto 0
    rw [show w 0 = (↑z.re : ℂ) by simp [w]] at hw'
    exact hw'.mono_left nhdsWithin_le_nhds
  have hb : ‖P z - P ↑z.re‖ ≤ c * ‖z - ↑z.re‖ := by
    apply le_of_tendsto_of_tendsto (((hc.tendsto.comp hw).const_sub (P z)).norm)
      ((hw.const_sub z).norm.const_mul _)
    filter_upwards [hw.eventually (isOpen_ball.mem_nhds hproj),self_mem_nhdsWithin] with t ht ht'
    exact hL.norm_sub_le ⟨hz,him⟩ ⟨ht,by simpa [w] using (show 0 < t from ht')⟩
  rw [he,sub_zero,show z - ↑z.re = ↑z.im * Complex.I by
    exact sub_eq_iff_eq_add'.mpr (Complex.re_add_im z).symm,
    norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos him] at hb
  exact hb

/-- A zero-trace remainder with vanishing differential on approach to
the base point extends by zero with arbitrarily small local Lipschitz constant. -/
private theorem upper_remainder_lipschitz (hc : 0 < c)
    (hbd : ∀ᶠ t : ℝ in 𝓝 a, ContinuousAt P ↑t ∧ P ↑t = 0)
    (hd : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (a:ℂ), DifferentiableAt ℝ P z)
    (ht : Tendsto (fderiv ℝ P) (𝓝[{z : ℂ | 0 < z.im}] (a:ℂ)) (𝓝 0)) :
    ∃ r : ℝ, 0 < r ∧ LipschitzOnWith c
      (fun z : ℂ => if 0 < z.im then P z else 0) (ball (a:ℂ) r) := by
  have hbound := ht.norm.eventually (eventually_lt_nhds
    (show ‖(0:ℂ →L[ℝ] ℂ)‖ < c by rw [norm_zero]; exact NNReal.coe_pos.mpr hc))
  have hr : Tendsto Complex.re (𝓝 (a:ℂ)) (𝓝 a) := by simpa using Complex.continuous_re.tendsto ↑a
  obtain ⟨r,hr',hb⟩ := Metric.mem_nhds_iff.mp
    ((hr.eventually hbd).and (eventually_nhdsWithin_iff.mp (hd.and hbound)))
  let U := ball (a:ℂ) r ∩ {z : ℂ | 0 < z.im}
  have hcv : Convex ℝ U := (convex_ball _ _).inter (convex_halfSpace_gt Complex.imLm.isLinear 0)
  have hl : LipschitzOnWith c P U := by
    refine hcv.lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
      (fun z hz => ((hb hz.1).2 hz.2).1) ?_
    intro z hz
    exact NNReal.coe_le_coe.mp ((hb hz.1).2 hz.2).2.le
  have hcross (x y : ℂ) (hx : x ∈ ball (a:ℂ) r) (hx' : 0 < x.im) (hy : ¬0 < y.im) :
      ‖P x‖ ≤ c * ‖x-y‖ := by
    have hv := upper_vertical_estimate hl hx hx' (hb hx).1.1 (hb hx).1.2
    refine hv.trans (mul_le_mul_of_nonneg_left ?_ c.coe_nonneg)
    have hi := Complex.im_le_norm (x-y)
    rw [Complex.sub_im] at hi
    linarith [le_of_not_gt hy]
  refine ⟨r,hr',lipschitzOnWith_iff_norm_sub_le.mpr ?_⟩
  intro x hx y hy
  split_ifs with hx' hy' hy'
  · exact hl.norm_sub_le ⟨hx,hx'⟩ ⟨hy,hy'⟩
  · rw [sub_zero]
    exact hcross x y hx hx' hy'
  · rw [zero_sub,norm_neg,norm_sub_rev]
    exact hcross y x hy hy' hx'
  · rw [sub_zero,norm_zero]
    positivity

/-- Quantitative inversion of an upper-side map whose limiting real
differential fixes the real axis and has positive normal imaginary part. -/
theorem angular_upper_linear_inverse {L : ℂ →L[ℝ] ℂ} {b : ℂ} (hb : 0 < b.im)
    (hL : ∀ z : ℂ, L z = ↑z.re + ↑z.im * b)
    (hbd : ∀ᶠ t : ℝ in 𝓝 a, ContinuousAt P ↑t ∧ P ↑t = ↑t)
    (hd : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (a:ℂ), DifferentiableAt ℝ P z)
    (ht : Tendsto (fderiv ℝ P) (𝓝[{z : ℂ | 0 < z.im}] (a:ℂ)) (𝓝 L)) :
    ∃ B : ℂ → ℂ, (∀ᶠ z in 𝓝 (a:ℂ), ContinuousAt B z) ∧
      (∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (a:ℂ), 0 < (B z).im ∧ P (B z) = z) ∧
      (∀ᶠ t : ℝ in 𝓝 a, B ↑t = ↑t) := by
  have hreal (t : ℝ) : L t = ↑t := by simp [hL]
  have him (z : ℂ) : (L z).im = z.im * b.im := by simp [hL]
  have hinj : Function.Injective L := by
    intro x y h
    have hi := congrArg Complex.im h
    rw [him,him] at hi
    have hxy := mul_right_cancel₀ hb.ne' hi
    rw [hL,hL,hxy] at h
    exact Complex.ext (Complex.ofReal_injective (add_right_cancel h)) hxy
  let e := (LinearEquiv.ofInjectiveEndo L.toLinearMap hinj).toContinuousLinearEquiv
  have he : (e : ℂ →L[ℝ] ℂ) = L := by ext z; rfl
  let c := ‖(e.symm : ℂ →L[ℝ] ℂ)‖₊⁻¹ / 2
  have hepos := e.subsingleton_or_nnNorm_symm_pos.resolve_left (not_subsingleton ℂ)
  have hc : 0 < c := half_pos (inv_pos.mpr hepos)
  have hclt : Subsingleton ℂ ∨ c < ‖(e.symm : ℂ →L[ℝ] ℂ)‖₊⁻¹ :=
    Or.inr (NNReal.half_lt_self (inv_pos.mpr hepos).ne')
  let R := P - ⇑L
  have hbr : ∀ᶠ t : ℝ in 𝓝 a, ContinuousAt R ↑t ∧ R ↑t = 0 := by
    filter_upwards [hbd] with t ht'
    exact ⟨ht'.1.sub L.continuous.continuousAt,by simp [R,ht'.2,hreal]⟩
  have hdr : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (a:ℂ), DifferentiableAt ℝ R z :=
    hd.mono (fun _ hz => hz.sub L.differentiableAt)
  have htr : Tendsto (fderiv ℝ R) (𝓝[{z : ℂ | 0 < z.im}] (a:ℂ)) (𝓝 0) := by
    have h := ht.sub_const L
    rw [sub_self] at h
    apply h.congr'
    filter_upwards [hd] with z hz
    rw [show R = P - ⇑L from rfl,fderiv_sub hz L.differentiableAt,L.fderiv]
  obtain ⟨r,hr,hR⟩ := upper_remainder_lipschitz hc hbr hdr htr
  let F := fun z : ℂ => L z + if 0 < z.im then R z else 0
  have hF : ApproximatesLinearOn F (e : ℂ →L[ℝ] ℂ) (ball (a:ℂ) r) c := by
    rw [he]
    apply LipschitzOnWith.approximatesLinearOn
    simpa only [show F - ⇑L = fun z : ℂ => if 0 < z.im then R z else 0 by
        ext z; simp only [F,Pi.sub_apply,add_sub_cancel_left]] using hR
  have hFt (t : ℝ) : F t = ↑t := by simp [F,hreal]
  let E := ApproximatesLinearOn.toOpenPartialHomeomorph F _ hF hclt isOpen_ball
  have hE : (↑E : ℂ → ℂ) = F := rfl
  have hEt (t : ℝ) : E t = ↑t := hFt t
  have ha : (a:ℂ) ∈ E.source := mem_ball_self hr
  have ha' := E.map_source ha
  rw [hEt] at ha'
  refine ⟨E.symm,?_,?_,?_⟩
  · filter_upwards [E.open_target.mem_nhds ha'] with z hz
    exact E.continuousAt_symm hz
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (E.open_target.mem_nhds ha')] with z hz hz'
    have h := E.right_inv hz'
    rw [hE] at h
    have hi : 0 < (E.symm z).im := by
      by_contra hn
      simp only [F,ite_eq_right hn,add_zero] at h
      have hy := congrArg Complex.im h
      rw [him] at hy
      exact (show 0 < z.im from hz).not_ge
        (hy ▸ mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) hb.le)
    exact ⟨hi,by simpa only [F,ite_eq_left hi,R,Pi.sub_apply,add_sub_cancel] using h⟩
  · filter_upwards [(Complex.continuous_ofReal.tendsto a).eventually
      (E.open_source.mem_nhds ha)] with t ht'
    have hx := E.left_inv ht'
    rwa [hEt] at hx

#print axioms angular_upper_linear_inverse

/-- Compose the upper-side inverse with a smooth map X from the upper
half-plane to the desired side of the contour. -/
private theorem angular_inverse_of_upper_chart {X A : ℂ → ℂ} {U : Set ℂ}
    {c b : ℂ} (hb : 0 < b.im)
    (hX : ContDiffAt ℝ 1 X (a:ℂ))
    (hL : ∀ z : ℂ, c * fderiv ℝ X (a:ℂ) z = ↑z.re + ↑z.im * b)
    (hi : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (a:ℂ), X z ∈ U)
    (hA : ∀ᶠ w in 𝓝 (X a), w ∈ U → DifferentiableAt ℂ A w)
    (hbd : ∀ᶠ t : ℝ in 𝓝 a, ContinuousAt A (X t) ∧ A (X t) = ↑t)
    (hd : Tendsto (deriv A) (𝓝[U] (X a)) (𝓝 c)) :
    ∃ B : ℂ → ℂ, (∀ᶠ w in 𝓝 (a:ℂ), ContinuousAt B w) ∧
      (∀ᶠ w in 𝓝[{z : ℂ | 0 < z.im}] (a:ℂ), B w ∈ U ∧ A (B w) = w) ∧
      (∀ᶠ t : ℝ in 𝓝 a, B ↑t = X ↑t) := by
  let P := A ∘ X
  let H := {z : ℂ | 0 < z.im}
  let L := c • fderiv ℝ X (a:ℂ)
  have hx : Tendsto X (𝓝[H] (a:ℂ)) (𝓝[U] (X a)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hX.continuousAt.continuousWithinAt,hi⟩
  have hc := hX.eventually (by simp)
  have hP : ∀ᶠ z in 𝓝[H] (a:ℂ), HasFDerivAt P (deriv A (X z) • fderiv ℝ X z) z := by
    filter_upwards [hi,hc.filter_mono nhdsWithin_le_nhds,
      (hX.continuousAt.tendsto.eventually hA).filter_mono nhdsWithin_le_nhds] with z hz hz' hz''
    exact (hz'' hz).hasDerivAt.comp_hasFDerivAt z (hz'.differentiableAt one_ne_zero).hasFDerivAt
  have hPc : ∀ᶠ t : ℝ in 𝓝 a, ContinuousAt P ↑t ∧ P ↑t = ↑t := by
    filter_upwards [hbd,(Complex.continuous_ofReal.tendsto a).eventually hc] with t ht ht'
    exact ⟨ht.1.comp ht'.continuousAt,ht.2⟩
  have hPd : Tendsto (fderiv ℝ P) (𝓝[H] (a:ℂ)) (𝓝 L) := by
    apply ((hd.comp hx).smul ((hX.continuousAt_fderiv one_ne_zero).tendsto.mono_left
      nhdsWithin_le_nhds)).congr'
    exact hP.mono (fun _ h => h.fderiv.symm)
  obtain ⟨Y,hY,hYI,hYt⟩ := angular_upper_linear_inverse (L := L) hb hL hPc
    (hP.mono (fun _ h => h.differentiableAt)) hPd
  have hy : Tendsto Y (𝓝 (a:ℂ)) (𝓝 (a:ℂ)) := by
    have hy' := hY.self_of_nhds.tendsto
    rwa [hYt.self_of_nhds] at hy'
  have hy' : Tendsto Y (𝓝[H] (a:ℂ)) (𝓝[H] (a:ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hy.mono_left nhdsWithin_le_nhds,hYI.mono (fun _ h => h.1)⟩
  refine ⟨X ∘ Y,?_,?_,?_⟩
  · filter_upwards [hY,hy.eventually hc] with z hz hz'
    exact hz'.continuousAt.comp hz
  · filter_upwards [hYI,hy'.eventually hi] with z hz hz'
    exact ⟨hz',hz.2⟩
  · exact hYt.mono (fun _ h => congrArg X h)

variable {s : ℝ → ℝ}

/-- The straightened variable has angular real part and positive inward height. -/
private def angularNormalChart (s : ℝ → ℝ) (z : ℂ) : ℂ :=
  radialMomentCurve s z.re - ↑z.im * Complex.exp (z.re*Complex.I)

private theorem angularNormalChart_real (s : ℝ → ℝ) (t : ℝ) :
    angularNormalChart s t = radialMomentCurve s t := by simp [angularNormalChart]

private theorem angularNormalChart_inside (hs : 0 < s a) (hc : ContinuousAt s a) :
    ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (a:ℂ), angularNormalChart s z ∈ angularInterior s := by
  let v := radialMomentCurve s
  have hp : 0 < ‖v a‖ := by
    unfold v radialMomentCurve
    rw [norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,Complex.norm_of_nonneg (by positivity)]
    exact mul_pos (Real.sqrt_pos.mpr hs) (exp_pos _)
  have hv : ContinuousAt v a := by unfold v radialMomentCurve; fun_prop
  have ht : Tendsto Complex.re (𝓝 (a:ℂ)) (𝓝 a) := by simpa using Complex.continuous_re.tendsto ↑a
  have hi : Tendsto Complex.im (𝓝 (a:ℂ)) (𝓝 0) := by simpa using Complex.continuous_im.tendsto ↑a
  have hb := hi.eventually_lt (hv.norm.tendsto.comp ht) hp
  filter_upwards [self_mem_nhdsWithin,hb.filter_mono nhdsWithin_le_nhds] with z hz hz'
  have him : 0 < z.im := hz
  refine ⟨z.re,‖v z.re‖ - z.im,sub_nonneg.mpr hz'.le,sub_lt_self _ him,?_⟩
  rw [circleMap_zero,Complex.ofReal_sub,sub_mul,← circleMap_zero]
  exact congrArg (· - ↑z.im * Complex.exp (z.re*Complex.I))
    (radialMomentCurve_eq_circleMap s z.re).symm

private theorem angularNormalChart_contDiff (hs : 0 < s a) (hc : ContDiffAt ℝ 1 s a) :
    ContDiffAt ℝ 1 (angularNormalChart s) (a:ℂ) := by
  have hr : ContDiffAt ℝ 1 (fun z : ℂ => (↑z.re : ℂ)) (a:ℂ) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp _ Complex.reCLM.contDiff.contDiffAt
  have hi : ContDiffAt ℝ 1 (fun z : ℂ => (↑z.im : ℂ)) (a:ℂ) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp _ Complex.imCLM.contDiff.contDiffAt
  have he := (hr.mul (contDiffAt_const (c := Complex.I))).cexp
  have hu : ContDiffAt ℝ 1 (fun t => √(s t) * exp (1-s t)) a :=
    (hc.sqrt hs.ne').mul ((contDiffAt_const.sub hc).exp)
  have hu' : ContDiffAt ℝ 1 (fun z : ℂ => (↑(√(s z.re) * exp (1-s z.re)) : ℂ)) (a:ℂ) := by
    have hq := hu.comp (f := (Complex.reCLM : ℂ → ℝ)) (a:ℂ) Complex.reCLM.contDiff.contDiffAt
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp _ hq
  exact (he.mul hu').sub (hi.mul he)

private theorem angularNormalChart_fderiv (hs : 0 < s a) (hc : ContDiffAt ℝ 1 s a) (z : ℂ) :
    fderiv ℝ (angularNormalChart s) (a:ℂ) z =
      ↑z.re * deriv (radialMomentCurve s) a + ↑z.im * (-Complex.exp (a*Complex.I)) := by
  let X := angularNormalChart s
  let e := Complex.exp (a*Complex.I)
  let D := fderiv ℝ X (a:ℂ)
  have hD : HasFDerivAt X D (a:ℂ) := ((angularNormalChart_contDiff hs hc).differentiableAt
    one_ne_zero).hasFDerivAt
  have h₁ : D 1 = deriv (radialMomentCurve s) a := by
    have h := hD.comp_hasDerivAt_of_eq a (hasDerivAt_id' a).ofReal_comp rfl
    simpa only [Function.comp_def,Complex.ofReal_one,X,angularNormalChart_real] using h.deriv.symm
  have h₂ : D Complex.I = -e := by
    let Y := fun t : ℝ => (a:ℂ) + t*Complex.I
    have hY : HasDerivAt Y Complex.I 0 := by
      simpa only [Complex.ofReal_one,one_mul] using
        (((hasDerivAt_id' (0:ℝ)).ofReal_comp).mul_const Complex.I).const_add (a:ℂ)
    have h := hD.comp_hasDerivAt_of_eq 0 hY (by simp [Y])
    have he : X ∘ Y = fun t : ℝ => radialMomentCurve s a - t*e := by
      funext t
      simp [X,Y,angularNormalChart,e]
    rw [he] at h
    simpa only [Complex.ofReal_one,one_mul] using h.unique
      ((((hasDerivAt_id' (0:ℝ)).ofReal_comp).mul_const e).const_sub (radialMomentCurve s a))
  have he : z.re • (1:ℂ) + z.im • Complex.I = z := by
    simp [Complex.real_smul]
  change D z = _
  conv_lhs => rw [← he,map_add,map_smul,map_smul,h₁,h₂,Complex.real_smul,Complex.real_smul]

private theorem angular_normal_coefficient_pos (hs : 0 < s a) (hc : ContDiffAt ℝ 1 s a) :
    0 < ((deriv (radialMomentCurve s) a)⁻¹ * (-Complex.exp (a*Complex.I))).im := by
  let u := fun t => √(s t) * exp (1-s t)
  let e := Complex.exp (a*Complex.I)
  let z := Complex.I * ↑(u a) + ↑(deriv u a)
  have hu : ContDiffAt ℝ 1 u a := (hc.sqrt hs.ne').mul ((contDiffAt_const.sub hc).exp)
  have hE := (((hasDerivAt_id' a).ofReal_comp).mul_const Complex.I).cexp
  have hd : HasDerivAt (radialMomentCurve s) (e*z) a := by
    have h' := hE.fun_mul (hu.differentiableAt one_ne_zero).hasDerivAt.ofReal_comp
    rw [Complex.ofReal_one,one_mul] at h'
    unfold z
    rw [mul_add,← mul_assoc]
    exact h'
  have hz : 0 < z.im := by
    have hp : 0 < u a := mul_pos (Real.sqrt_pos.mpr hs) (exp_pos _)
    simpa [z] using hp
  have hz' : z ≠ 0 := by
    intro h
    rw [h,Complex.zero_im] at hz
    exact (lt_irrefl _) hz
  have he : e ≠ 0 := Complex.exp_ne_zero _
  rw [hd.deriv,show (e*z)⁻¹ * (-Complex.exp (a*Complex.I)) = -z⁻¹ by
    change (e*z)⁻¹ * (-e) = -z⁻¹
    field_simp,Complex.neg_im,Complex.inv_im,neg_div,neg_neg]
  exact div_pos hz (Complex.normSq_pos.mpr hz')

/-- A continuous inverse branch near a real angle. Every sufficiently
nearby upper half-plane point has its selected preimage in the radial
interior. The real restriction is the original contour parametrization. -/
theorem angular_local_inverse {A : ℂ → ℂ} (hs : 0 < s a) (hc : ContDiffAt ℝ 1 s a)
    (hi : ∀ᶠ z in 𝓝 (radialMomentCurve s a), z ∈ angularInterior s → AnalyticAt ℂ A z)
    (hb : ∀ᶠ t in 𝓝 a, ContinuousAt A (radialMomentCurve s t) ∧
      A (radialMomentCurve s t) = ↑t)
    (hd : Tendsto (deriv A) (𝓝[angularInterior s] (radialMomentCurve s a))
      (𝓝 (deriv (radialMomentCurve s) a)⁻¹)) :
    ∃ B : ℂ → ℂ, (∀ᶠ w in 𝓝 (a:ℂ), ContinuousAt B w) ∧
      (∀ᶠ w in 𝓝[{z : ℂ | 0 < z.im}] (a:ℂ), B w ∈ angularInterior s ∧ A (B w) = w) ∧
      (∀ᶠ t : ℝ in 𝓝 a, B ↑t = radialMomentCurve s t) := by
  let d := deriv (radialMomentCurve s) a
  let b := d⁻¹ * (-Complex.exp (a*Complex.I))
  have hd0 : d ≠ 0 := (angular_profile_derivatives hc hs 0).2.2.2.2
  have hL (z : ℂ) : d⁻¹ * fderiv ℝ (angularNormalChart s) (a:ℂ) z = ↑z.re + ↑z.im * b := by
    rw [angularNormalChart_fderiv hs hc z]
    change d⁻¹ * (↑z.re * d + ↑z.im * (-Complex.exp (a*Complex.I))) = _
    unfold b
    rw [mul_add,← mul_assoc,mul_comm d⁻¹, mul_assoc,inv_mul_cancel₀ hd0,mul_one]
    ring
  have hA : ∀ᶠ z in 𝓝 (angularNormalChart s a), z ∈ angularInterior s → DifferentiableAt ℂ A z := by
    rw [angularNormalChart_real]
    exact hi.mono (fun _ h hz => (h hz).differentiableAt)
  have hbd : ∀ᶠ t : ℝ in 𝓝 a, ContinuousAt A (angularNormalChart s t) ∧
      A (angularNormalChart s t) = ↑t := by simpa only [angularNormalChart_real] using hb
  obtain ⟨B,hB,hBI,hBt⟩ := angular_inverse_of_upper_chart (angular_normal_coefficient_pos hs hc)
    (angularNormalChart_contDiff hs hc) hL (angularNormalChart_inside hs hc.continuousAt)
    hA hbd (by rw [angularNormalChart_real]; exact hd)
  exact ⟨B,hB,hBI,by simpa only [angularNormalChart_real] using hBt⟩

#print axioms angular_local_inverse
end Wigner.Oval
end
