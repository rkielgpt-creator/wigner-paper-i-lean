module
public import DividedChord
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

@[expose] public section

/-! Local quadratic normal form with a moving complex parameter. The depth
is divided twice in the boundary variable. The inverse is joint in both
variables and its vertical derivative is computed at the support point. -/

noncomputable section
namespace Wigner.Oval
open Real Set Filter Metric Topology Wigner.Strip.Interior
open scoped ContDiff

variable {t : ℂ} {D B : ℂ → ℂ → ℂ}

def divideAtZero (D : ℂ → ℂ → ℂ) (s u : ℂ) := dd (D s) u 0

private theorem divideAtZero_zero (D : ℂ → ℂ → ℂ) (s : ℂ) :
    divideAtZero D s 0 = deriv (D s) 0 := by
  simp [divideAtZero, dd, seg]

private theorem divideAtZero_joint (hD : AnalyticAt ℂ (Function.uncurry D) (t,0)) :
    AnalyticAt ℂ (Function.uncurry (divideAtZero D)) (t,0) ∧
    ∀ᶠ p : ℂ × ℂ in 𝓝 (t,0), D p.1 p.2 = D p.1 0 + p.2 * divideAtZero D p.1 p.2 := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp hD.eventually_analyticAt
  rw [← ball_prod_same] at h
  have hA : AnalyticOnNhd ℂ (Function.uncurry D) (ball t r ×ˢ ball 0 r) := h
  have h0 := mem_ball_self (x := (0:ℂ)) hr
  refine ⟨joint_dd isOpen_ball isOpen_ball (convex_ball (0:ℂ) r) hA
    (y := fun _ => 0) (fun _ _ => analyticAt_const) (fun _ _ => h0) _
    ⟨mem_ball_self hr,h0⟩, ?_⟩
  have hm : ball t r ×ˢ ball (0:ℂ) r ∈ 𝓝 (t,0) := by
    rw [ball_prod_same]
    exact ball_mem_nhds _ hr
  filter_upwards [hm] with p hp
  have hd : AnalyticOnNhd ℂ (D p.1) (ball 0 r) :=
    fun u hu => (hA (p.1,u) ⟨hp.1,hu⟩).curry_right
  unfold divideAtZero
  linear_combination dd_mul hd (convex_ball 0 r) hp.2 h0

private theorem divideAtZero_deriv (hD : AnalyticAt ℂ (Function.uncurry D) (t,0)) :
    deriv (deriv (D t)) 0 = 2 * deriv (divideAtZero D t) 0 := by
  obtain ⟨hA,hE⟩ := divideAtZero_joint hD
  let g := divideAtZero D t
  have hg : AnalyticAt ℂ g 0 := hA.curry_right
  have he : D t =ᶠ[𝓝 0] fun u => D t 0 + u * g u :=
    (continuousAt_const.prodMk_nhds continuousAt_id).eventually hE
  have he' : deriv (D t) =ᶠ[𝓝 0] fun u => g u + u * deriv g u := by
    filter_upwards [he.deriv, hg.eventually_analyticAt] with u hu hgu
    rw [hu]
    simpa using (((hasDerivAt_id' u).mul hgu.differentiableAt.hasDerivAt).const_add (D t 0)).deriv
  rw [he'.deriv_eq]
  simpa only [Pi.mul_apply, Pi.add_apply, mul_zero, zero_mul, one_mul, add_zero, two_mul] using!
    (hg.differentiableAt.hasDerivAt.add
      ((hasDerivAt_id' (0:ℂ)).mul hg.deriv.differentiableAt.hasDerivAt)).deriv

/-- The coefficient of inward depth after division by the squared boundary parameter. -/
def depthCoeff (D : ℂ → ℂ → ℂ) := divideAtZero (divideAtZero D)

theorem depthCoeff_zero (hD : AnalyticAt ℂ (Function.uncurry D) (t,0)) :
    depthCoeff D t 0 = deriv (deriv (D t)) 0 / 2 := by
  rw [depthCoeff, divideAtZero_zero, divideAtZero_deriv hD]
  ring

theorem depthCoeff_joint (hD : AnalyticAt ℂ (Function.uncurry D) (t,0)) :
    AnalyticAt ℂ (Function.uncurry (depthCoeff D)) (t,0) :=
  (divideAtZero_joint (divideAtZero_joint hD).1).1

theorem depthCoeff_mul (hD : AnalyticAt ℂ (Function.uncurry D) (t,0))
    (hz : ∀ᶠ s in 𝓝 t, D s 0 = 0 ∧ deriv (D s) 0 = 0) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (t,0), D p.1 p.2 = p.2 ^ 2 * depthCoeff D p.1 p.2 := by
  obtain ⟨hA,hE⟩ := divideAtZero_joint hD
  filter_upwards [hE, (divideAtZero_joint hA).2, continuousAt_fst.eventually hz]
    with p hp hq hs
  rw [hp,hs.1,hq,divideAtZero_zero,hs.2,depthCoeff]
  ring

/-- Principal square root, used only near a strictly positive real value. -/
def localRoot (z : ℂ) : ℂ := z ^ (2⁻¹ : ℂ)

theorem localRoot_sq (z : ℂ) : localRoot z ^ 2 = z :=
  Complex.cpow_ofNat_inv_pow z 2

theorem localRoot_real {x : ℝ} (hx : 0 ≤ x) :
    localRoot x = (√x : ℝ) := by
  rw [localRoot, Real.sqrt_eq_rpow, Complex.ofReal_cpow hx]
  simp

theorem localRoot_joint {f : ℂ × ℂ → ℂ} {p : ℂ × ℂ} {x : ℝ}
    (hf : AnalyticAt ℂ f p) (he : f p = x) (hx : 0 < x) :
    AnalyticAt ℂ (fun q => localRoot (f q)) p :=
  hf.cpow analyticAt_const (he.symm ▸ Complex.ofReal_mem_slitPlane.mpr hx)

/-- The new signed coordinate. -/
def depthCoord (D : ℂ → ℂ → ℂ) (s u : ℂ) := u * localRoot (depthCoeff D s u)

theorem depthCoord_sq (hD : AnalyticAt ℂ (Function.uncurry D) (t,0))
    (hz : ∀ᶠ s in 𝓝 t, D s 0 = 0 ∧ deriv (D s) 0 = 0) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (t,0), depthCoord D p.1 p.2 ^ 2 = D p.1 p.2 := by
  filter_upwards [depthCoeff_mul hD hz] with p hp
  rw [depthCoord, mul_pow, localRoot_sq, hp]

private theorem joint_scale_inverse (hB : AnalyticAt ℂ (Function.uncurry B) (t,0))
    (hn : B t 0 ≠ 0) :
    ∃ U : ℂ → ℂ → ℂ, AnalyticAt ℂ (Function.uncurry U) (t,0) ∧
      U t 0 = 0 ∧ deriv (U t) 0 = (B t 0)⁻¹ ∧
      (∀ᶠ p : ℂ × ℂ in 𝓝 (t,0), U p.1 (p.2 * B p.1 p.2) = p.2) ∧
      (∀ᶠ q : ℂ × ℂ in 𝓝 (t,0), U q.1 q.2 * B q.1 (U q.1 q.2) = q.2) := by
  let F (p : ℂ × ℂ) := (p.1,p.2 * B p.1 p.2)
  let A := (ContinuousLinearEquiv.refl ℂ ℂ).prodCongr
    (LinearEquiv.smulOfNeZero ℂ ℂ (B t 0) hn).toContinuousLinearEquiv
  have ha : AnalyticAt ℂ F (t,0) := analyticAt_fst.prod (analyticAt_snd.fun_mul hB)
  have hd : HasFDerivAt F (A : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (t,0) := by
    have h := hasFDerivAt_fst.prodMk (hasFDerivAt_snd.mul hB.differentiableAt.hasFDerivAt)
    convert! h using 1
    apply ContinuousLinearMap.ext
    intro p
    apply Prod.ext
    · rfl
    · change B t 0 * p.2 = (0:ℂ) * (fderiv ℂ (Function.uncurry B) (t,0) p) + B t 0 * p.2
      rw [zero_mul, zero_add]
  have hF : F (t,0) = (t,0) := by simp [F]
  have hc : ContDiffAt ℂ ω F (t,0) := ha.contDiffAt
  have hnω : (ω : ℕ∞ω) ≠ 0 := WithTop.top_ne_zero
  let G := hc.localInverse hd hnω
  have hs := hc.hasStrictFDerivAt hd hnω
  have hg : AnalyticAt ℂ G (t,0) := hF ▸ (hc.to_localInverse hd hnω).analyticAt
  have hg0 : G (t,0) = (t,0) := by
    simpa only [hF] using hc.localInverse_apply_image hd hnω
  have hi : HasFDerivAt G (A.symm : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (t,0) := by
    simpa only [hF] using! hs.to_localInverse.hasFDerivAt
  refine ⟨fun s v => (G (s,v)).2, analyticAt_snd.fun_comp hg, congrArg Prod.snd hg0, ?_, ?_, ?_⟩
  · have hh := (hasFDerivAt_snd.comp (t,(0:ℂ)) hi).comp_hasDerivAt 0
      ((hasDerivAt_const (0:ℂ) t).prodMk (hasDerivAt_id' (0:ℂ)))
    change deriv (fun v => (G (t,v)).2) 0 = (B t 0)⁻¹
    have h : deriv (fun v => (G (t,v)).2) 0 = (B t 0)⁻¹ * 1 := hh.deriv
    rwa [mul_one] at h
  · filter_upwards [hs.eventually_left_inverse] with p hp
    exact congrArg Prod.snd hp
  · have hr : ∀ᶠ q in 𝓝 (t,(0:ℂ)), F (G q) = q := by
      simpa only [hF] using! hs.eventually_right_inverse
    filter_upwards [hr] with q hq
    have hf : (G q).1 = q.1 := by exact (congrArg Prod.fst hq : (F (G q)).1 = q.1)
    have h : (G q).2 * B (G q).1 (G q).2 = q.2 := congrArg Prod.snd hq
    rwa [hf] at h

/-- A local two-sided holomorphic change of coordinate preserving the first
parameter, with exact depth and the positive branch at the centre. -/
structure DepthInverse (D U : ℂ → ℂ → ℂ) (t : ℂ) : Prop where
  coord : AnalyticAt ℂ (Function.uncurry (depthCoord D)) (t,0)
  joint : AnalyticAt ℂ (Function.uncurry U) (t,0)
  zero : U t 0 = 0
  slope : deriv (U t) 0 = (localRoot (deriv (deriv (D t)) 0 / 2))⁻¹
  left : ∀ᶠ p : ℂ × ℂ in 𝓝 (t,0), U p.1 (depthCoord D p.1 p.2) = p.2
  right : ∀ᶠ q : ℂ × ℂ in 𝓝 (t,0), depthCoord D q.1 (U q.1 q.2) = q.2
  depth : ∀ᶠ q : ℂ × ℂ in 𝓝 (t,0), D q.1 (U q.1 q.2) = q.2 ^ 2

/-- At a nondegenerate moving minimum of the depth, the signed square-root
coordinate has a joint analytic inverse. -/
theorem exists_depthInverse {a : ℝ} (hD : AnalyticAt ℂ (Function.uncurry D) (t,0))
    (hz : ∀ᶠ s in 𝓝 t, D s 0 = 0 ∧ deriv (D s) 0 = 0)
    (ha : 0 < a) (hacc : deriv (deriv (D t)) 0 = a) :
    ∃ U, DepthInverse D U t := by
  let B (s u : ℂ) := localRoot (depthCoeff D s u)
  have hp : 0 < a/2 := by positivity
  have he : depthCoeff D t 0 = ((a/2 : ℝ) : ℂ) := by
    rw [depthCoeff_zero hD, hacc]
    push_cast
    rfl
  have hB : AnalyticAt ℂ (Function.uncurry B) (t,0) :=
    localRoot_joint (depthCoeff_joint hD) he hp
  have hn : B t 0 ≠ 0 := by
    rw [show B t 0 = _ from congrArg localRoot he, localRoot_real hp.le]
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hp).ne'
  obtain ⟨U,hU,h0,h1,hL,hR⟩ := joint_scale_inverse hB hn
  refine ⟨U, analyticAt_snd.fun_mul hB,hU,h0,?_,hL,hR,?_⟩
  · rw [h1, ← depthCoeff_zero hD]
  · have ht : Tendsto (fun q : ℂ × ℂ => (q.1,U q.1 q.2)) (𝓝 (t,0)) (𝓝 (t,0)) := by
      have h := (continuousAt_fst.prodMk hU.continuousAt).tendsto
      simpa only [Function.uncurry_apply_pair,h0] using! h
    filter_upwards [ht.eventually (depthCoord_sq hD hz), hR] with q hq hr
    change depthCoord D q.1 (U q.1 q.2) = q.2 at hr
    change depthCoord D q.1 (U q.1 q.2) ^ 2 = D q.1 (U q.1 q.2) at hq
    rw [← hq,hr]

#print axioms depthCoeff_zero
#print axioms depthCoord_sq
#print axioms exists_depthInverse

end Wigner.Oval
