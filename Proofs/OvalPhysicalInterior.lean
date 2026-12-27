module
public import OvalPhysicalPair

@[expose] public section

/-! The physical chord at an interior line. Transverse frontier arcs at
a single angle and level give two holomorphic inverse parameters. Their
real traces determine the actual indicator integral by strict convexity. -/

noncomputable section
namespace Wigner.Oval
open Real Set Filter Topology Wigner.Fock
open scoped ComplexConjugate ContDiff

/-- Local change of variables from angle and arc parameter to angle and level. -/
structure LevelInverse (X U : ℂ → ℂ → ℂ) (t x r : ℂ) : Prop where
  joint : AnalyticAt ℂ (Function.uncurry U) (t,x)
  base : U t x = r
  left : ∀ᶠ p : ℂ × ℂ in 𝓝 (t,r), U p.1 (X p.1 p.2) = p.2
  right : ∀ᶠ p : ℂ × ℂ in 𝓝 (t,x), X p.1 (U p.1 p.2) = p.2

section Inverse
variable {X U : ℂ → ℂ → ℂ} {t x r : ℂ}

theorem exists_levelInverse (hX : AnalyticAt ℂ (Function.uncurry X) (t,r))
    (hx : X t r = x) (hn : deriv (X t) r ≠ 0) : ∃ U, LevelInverse X U t x r := by
  let F (p : ℂ × ℂ) := (p.1,X p.1 p.2)
  let L := fderiv ℂ (Function.uncurry X) (t,r)
  let A := (ContinuousLinearMap.fst ℂ ℂ ℂ).prod L
  have ha : AnalyticAt ℂ F (t,r) := analyticAt_fst.prod hX
  have hd : HasFDerivAt F A (t,r) := hasFDerivAt_fst.prodMk hX.differentiableAt.hasFDerivAt
  have hl : deriv (X t) r = L (0,1) := (hX.differentiableAt.hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_const r t).prodMk (hasDerivAt_id' r))).deriv
  have hi : Function.Injective A.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    have hs : p.1 = 0 := by exact (congrArg Prod.fst hp : (A.toLinearMap p).1 = (0:ℂ))
    have hy : L p = 0 := by exact (congrArg Prod.snd hp : (A.toLinearMap p).2 = (0:ℂ))
    have he : p = p.2 • ((0,1) : ℂ × ℂ) := by ext <;> simp [hs]
    rw [he,map_smul,smul_eq_mul,← hl] at hy
    exact Prod.ext hs ((mul_eq_zero.mp hy).resolve_right hn)
  let e := (LinearEquiv.ofBijective A.toLinearMap
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
  have hd' : HasFDerivAt F (e : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (t,r) := hd
  have hc : ContDiffAt ℂ ω F (t,r) := ha.contDiffAt
  have hnω : (ω : ℕ∞ω) ≠ 0 := WithTop.top_ne_zero
  let G := hc.localInverse hd' hnω
  have hs := hc.hasStrictFDerivAt hd' hnω
  have hF : F (t,r) = (t,x) := by simp [F,hx]
  have hg : AnalyticAt ℂ G (t,x) := hF ▸ (hc.to_localInverse hd' hnω).analyticAt
  have hg0 : G (t,x) = (t,r) := by
    simpa only [hF] using hc.localInverse_apply_image hd' hnω
  refine ⟨fun s v => (G (s,v)).2, analyticAt_snd.fun_comp hg, congrArg Prod.snd hg0, ?_, ?_⟩
  · filter_upwards [hs.eventually_left_inverse] with p hp
    exact congrArg Prod.snd hp
  · have hr : ∀ᶠ q in 𝓝 (t,x), F (G q) = q := by
      simpa only [hF] using! hs.eventually_right_inverse
    filter_upwards [hr] with q hq
    have hf : (G q).1 = q.1 := by exact (congrArg Prod.fst hq : (F (G q)).1 = q.1)
    have hh : X (G q).1 (G q).2 = q.2 := congrArg Prod.snd hq
    rwa [hf] at hh

theorem LevelInverse.reflects (h : LevelInverse X U t x r) (ht : conj t = t)
    (hr : conj r = r) (hX : ReflectsPair X t r) : ReflectsPair U t x := by
  have hm : Tendsto (fun p : ℂ × ℂ => (p.1,U p.1 p.2)) (𝓝 (t,x)) (𝓝 (t,r)) := by
    simpa only [Function.uncurry_apply_pair,h.base] using!
      (continuousAt_fst.prodMk h.joint.continuousAt).tendsto
  have hc : Tendsto (fun p : ℂ × ℂ => (conj p.1,conj p.2)) (𝓝 (t,r)) (𝓝 (t,r)) := by
    have hh : ContinuousAt (fun p : ℂ × ℂ => (conj p.1,conj p.2)) (t,r) := by fun_prop
    simpa only [ht,hr] using hh.tendsto
  filter_upwards [hm.eventually hX,hm.eventually (hc.eventually h.left),h.right] with p hp hq he
  change X (conj p.1) (conj (U p.1 p.2)) = conj (X p.1 (U p.1 p.2)) at hp
  change U (conj p.1) (X (conj p.1) (conj (U p.1 p.2))) = conj (U p.1 p.2) at hq
  rwa [hp,he] at hq

end Inverse

/-- Data at a single transverse intersection in the original Cartesian arc. -/
structure PlaneArc.Transverse (P : PlaneArc) (K : Set ℂ) (t x r : ℝ) : Prop where
  ax : AnalyticAt ℂ P.x r
  ay : AnalyticAt ℂ P.y r
  trace : P.RealTrace r
  boundary : ∀ᶠ u : ℝ in 𝓝 r, P.point u ∈ frontier K
  level : P.normalR t r = x
  regular : deriv (P.normal t) r ≠ 0

variable {P Q : PlaneArc} {K : Set ℂ} {t x r q : ℝ}

theorem PlaneArc.Transverse.inverse (h : P.Transverse K t x r) :
    ∃ U, LevelInverse P.normal U t x r ∧ ReflectsPair U t x ∧
      AnalyticAt ℂ (Function.uncurry P.transverse) (t,r) := by
  have hx : AnalyticAt ℂ (fun p : ℂ × ℂ => P.x p.2) (t,r) :=
    h.ax.fun_comp (f := Prod.snd) (x := ((t:ℂ),(r:ℂ))) analyticAt_snd
  have hy : AnalyticAt ℂ (fun p : ℂ × ℂ => P.y p.2) (t,r) :=
    h.ay.fun_comp (f := Prod.snd) (x := ((t:ℂ),(r:ℂ))) analyticAt_snd
  have hc : AnalyticAt ℂ (fun p : ℂ × ℂ => Complex.cos p.1) (t,r) :=
    Complex.analyticAt_cos.fun_comp analyticAt_fst
  have hs : AnalyticAt ℂ (fun p : ℂ × ℂ => Complex.sin p.1) (t,r) :=
    Complex.analyticAt_sin.fun_comp analyticAt_fst
  have hn : AnalyticAt ℂ (Function.uncurry P.normal) (t,r) :=
    (hc.fun_mul hx).fun_add (hs.fun_mul hy)
  have hX : ReflectsPair P.normal t r := by
    have ha := ReflectsAt.of_real h.ax (h.trace.mono fun _ hu => hu.1)
    have hb := ReflectsAt.of_real h.ay (h.trace.mono fun _ hu => hu.2)
    filter_upwards [continuousAt_snd.eventually ha,continuousAt_snd.eventually hb] with p hp hq
    rw [normal,normal,hp,hq,Complex.cos_conj,Complex.sin_conj,map_add,map_mul,map_mul]
  have h0 : P.normal t r = x := by
    have he : P.normal (conj (t:ℂ)) (conj (r:ℂ)) = conj (P.normal t r) := hX.self_of_nhds
    rw [Complex.conj_ofReal,Complex.conj_ofReal] at he
    rw [← h.level,normalR_eq,Complex.conj_eq_iff_re.mp he.symm]
  obtain ⟨U,hU⟩ := exists_levelInverse hn h0 h.regular
  exact ⟨U,hU,hU.reflects (Complex.conj_ofReal t) (Complex.conj_ofReal r) hX,
    (hc.fun_mul hy).fun_sub (hs.fun_mul hx)⟩

theorem PlaneArc.Transverse.frontierGraph (h : P.Transverse K t x r) :
    ∃ Y : ℂ → ℂ → ℂ, AnalyticAt ℂ (Function.uncurry Y) (t,x) ∧
      Y t x = P.transverse t r ∧
      ∀ᶠ p : ℝ × ℝ in 𝓝 (t,x),
        (Y p.1 p.2).im = 0 ∧ ray p.1 p.2 (Y p.1 p.2).re ∈ frontier K := by
  obtain ⟨U,hU,hR,hY⟩ := h.inverse
  have hY' : AnalyticAt ℂ (Function.uncurry P.transverse) (t,U t x) := by
    rw [hU.base]; exact hY
  let Y (s v : ℂ) := P.transverse s (U s v)
  have ha : AnalyticAt ℂ (Function.uncurry Y) (t,x) :=
    hY'.fun_comp (f := fun p : ℂ × ℂ => (p.1,U p.1 p.2)) (analyticAt_fst.prod hU.joint)
  refine ⟨Y,ha,congrArg (P.transverse t) hU.base,?_⟩
  have hc : Tendsto (fun p : ℝ × ℝ => ((p.1:ℂ),(p.2:ℂ))) (𝓝 (t,x)) (𝓝 ((t:ℂ),(x:ℂ))) :=
    (show ContinuousAt (fun p : ℝ × ℝ => ((p.1:ℂ),(p.2:ℂ))) (t,x) by fun_prop).tendsto
  have hm : Tendsto (fun p : ℝ × ℝ => (U p.1 p.2).re) (𝓝 (t,x)) (𝓝 r) := by
    have he := (Complex.continuous_re.continuousAt.comp hU.joint.continuousAt).tendsto.comp hc
    simpa only [Function.comp_apply,Function.uncurry_apply_pair,hU.base,Complex.ofReal_re] using! he
  filter_upwards [hc.eventually hR,hc.eventually hU.right,hm.eventually h.trace,
    hm.eventually h.boundary] with p hr he htr hb
  let u := (U p.1 p.2).re
  change U (conj (p.1:ℂ)) (conj (p.2:ℂ)) = conj (U p.1 p.2) at hr
  rw [Complex.conj_ofReal,Complex.conj_ofReal] at hr
  have hu : (u:ℂ) = U p.1 p.2 := Complex.conj_eq_iff_re.mp hr.symm
  have hx : P.normalR p.1 u = p.2 := by
    change P.normal p.1 (U p.1 p.2) = p.2 at he
    rw [normalR_eq,hu,he,Complex.ofReal_re]
  change (P.x u).im = 0 ∧ (P.y u).im = 0 at htr
  have hy : (Y p.1 p.2).im = 0 := by
    rw [show Y p.1 p.2 = P.transverse p.1 u by rw [hu]]
    simp [transverse,← Complex.ofReal_cos,← Complex.ofReal_sin,htr.1,htr.2]
  have hv : P.transverseR p.1 u = (Y p.1 p.2).re := by rw [transverseR_eq,hu]
  refine ⟨hy,?_⟩
  rw [← hv,← hx,ray_normal_transverse]
  exact hb

/-- The unnormalized integral has a jointly analytic, strictly positive
real trace. No choice of projection endpoints is needed here. -/
theorem exists_transverseChord (hclosed : IsClosed K) (hk : StrictConvex ℝ K)
    (hP : P.Transverse K t x r) (hQ : Q.Transverse K t x q)
    (ho : P.transverseR t r < Q.transverseR t q) :
    ∃ L : ℂ → ℂ → ℂ, AnalyticAt ℂ (Function.uncurry L) (t,x) ∧
      ∀ᶠ p : ℝ × ℝ in 𝓝 (t,x), chordSlice K p.1 p.2 = L p.1 p.2 ∧
        (L p.1 p.2).im = 0 ∧ 0 < (L p.1 p.2).re := by
  obtain ⟨Y,hY,hY0,hY'⟩ := hP.frontierGraph
  obtain ⟨Z,hZ,hZ0,hZ'⟩ := hQ.frontierGraph
  refine ⟨fun s v => Z s v - Y s v,hZ.fun_sub hY,?_⟩
  have hc : ContinuousAt (fun p : ℝ × ℝ => ((p.1:ℂ),(p.2:ℂ))) (t,x) := by fun_prop
  have hord : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,x), (Y p.1 p.2).re < (Z p.1 p.2).re := by
    have hy := Complex.continuous_re.continuousAt.comp (hY.continuousAt.comp (f := fun p : ℝ × ℝ => ((p.1:ℂ),(p.2:ℂ))) hc)
    have hz := Complex.continuous_re.continuousAt.comp (hZ.continuousAt.comp (f := fun p : ℝ × ℝ => ((p.1:ℂ),(p.2:ℂ))) hc)
    apply hy.eventually_lt hz
    change (Y t x).re < (Z t x).re
    rw [hY0,hZ0,← PlaneArc.transverseR_eq,← PlaneArc.transverseR_eq]
    exact ho
  filter_upwards [hY',hZ',hord] with p hy hz hh
  refine ⟨?_,by rw [Complex.sub_im,hz.1,hy.1,sub_zero],by rw [Complex.sub_re]; exact sub_pos.mpr hh⟩
  rw [chordSlice_of_frontier hclosed hk hy.2 hz.2 hh,Complex.ofReal_sub,
    Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hz.1),
    Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hy.1)]

/-- Interior counterpart of the two endpoint germs, on an open real
neighbourhood of the given angle and physical line coordinate. -/
structure InteriorGerm (K : Set ℂ) (A B : ℂ → ℂ) (g : ℂ → ℂ → ℂ)
    (t x : ℝ) : Prop where
  joint : AnalyticAt ℂ (Function.uncurry g) (t,x)
  chord : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,x),
    chordSlice K p.1 p.2 =
      2 * ((√((p.2-(A p.1).re)*((B p.1).re-p.2)) : ℝ) : ℂ) * g p.1 p.2
  positive : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,x), (g p.1 p.2).im = 0 ∧ 0 < (g p.1 p.2).re

variable {A B : ℂ → ℂ}

/-- Use the holomorphic endpoints supplied by the support calculation.
The proof needs only their real traces and the strict interior inequality. -/
theorem exists_physicalInteriorGerm (hclosed : IsClosed K) (hk : StrictConvex ℝ K)
    (hP : P.Transverse K t x r) (hQ : Q.Transverse K t x q)
    (ho : P.transverseR t r < Q.transverseR t q)
    (hA : AnalyticAt ℂ A t) (hB : AnalyticAt ℂ B t)
    (hr : ∀ᶠ s : ℝ in 𝓝 t, (A s).im = 0 ∧ (B s).im = 0)
    (hx : x ∈ Ioo (A t).re (B t).re) : ∃ g, InteriorGerm K A B g t x := by
  obtain ⟨L,hL,hL'⟩ := exists_transverseChord hclosed hk hP hQ ho
  let D (p : ℂ × ℂ) := (p.2 - A p.1) * (B p.1 - p.2)
  let d (p : ℝ × ℝ) := (p.2 - (A p.1).re) * ((B p.1).re - p.2)
  let N (p : ℂ × ℂ) := 2 * localRoot (D p)
  have hd : 0 < d (t,x) := mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
  have hD : AnalyticAt ℂ D (t,x) := by
    have ha : AnalyticAt ℂ (fun p : ℂ × ℂ => A p.1) (t,x) :=
      hA.fun_comp (f := Prod.fst) (x := ((t:ℂ),(x:ℂ))) analyticAt_fst
    have hb : AnalyticAt ℂ (fun p : ℂ × ℂ => B p.1) (t,x) :=
      hB.fun_comp (f := Prod.fst) (x := ((t:ℂ),(x:ℂ))) analyticAt_fst
    exact (analyticAt_snd.fun_sub ha).fun_mul (hb.fun_sub analyticAt_snd)
  have he : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,x), D (p.1,p.2) = d p := by
    filter_upwards [continuousAt_fst.eventually hr] with p hp
    dsimp [D,d]
    push_cast
    rw [Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hp.1),
      Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hp.2)]
  have hN : AnalyticAt ℂ N (t,x) :=
    analyticAt_const.fun_mul (localRoot_joint hD he.self_of_nhds hd)
  have hc : ContinuousAt d (t,x) := by
    have ha := hA.re_ofReal.continuousAt.comp (f := Prod.fst) (x := (t,x)) continuousAt_fst
    have hb := hB.re_ofReal.continuousAt.comp (f := Prod.fst) (x := (t,x)) continuousAt_fst
    exact (continuousAt_snd.sub ha).mul (hb.sub continuousAt_snd)
  have hv : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,x),
      N (p.1,p.2) = ((2 * √(d p) : ℝ) : ℂ) ∧ 0 < 2 * √(d p) := by
    filter_upwards [he,continuousAt_const.eventually_lt hc hd] with p hp hp'
    dsimp [N]
    rw [hp,localRoot_real hp'.le,Complex.ofReal_mul,Complex.ofReal_ofNat]
    exact ⟨rfl,by positivity⟩
  have hn : N (t,x) ≠ 0 := by
    rw [hv.self_of_nhds.1]
    exact Complex.ofReal_ne_zero.mpr hv.self_of_nhds.2.ne'
  refine ⟨fun s v => L s v / N (s,v),hL.fun_div hN hn,?_,?_⟩
  · filter_upwards [hv,hL'] with p hp hl
    have hn' : N (p.1,p.2) ≠ 0 := by
      rw [hp.1]
      exact Complex.ofReal_ne_zero.mpr hp.2.ne'
    have he' : N (p.1,p.2) = 2 * ((√(d p) : ℝ) : ℂ) := by
      rw [hp.1,Complex.ofReal_mul,Complex.ofReal_ofNat]
    change chordSlice K p.1 p.2 = 2 * ((√(d p) : ℝ) : ℂ) * (L p.1 p.2 / N (p.1,p.2))
    rw [hl.1,← he',mul_div_cancel₀ _ hn']
  · filter_upwards [hv,hL'] with p hp hl
    have he' := Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hl.2.1)
    rw [hp.1,← he',← Complex.ofReal_div,Complex.ofReal_im,Complex.ofReal_re]
    exact ⟨rfl,div_pos hl.2.2 hp.2⟩

#print axioms exists_levelInverse
#print axioms LevelInverse.reflects
#print axioms PlaneArc.Transverse.frontierGraph
#print axioms exists_transverseChord
#print axioms exists_physicalInteriorGerm
end Wigner.Oval
