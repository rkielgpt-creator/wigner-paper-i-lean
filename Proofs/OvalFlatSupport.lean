module
public import OvalRealFrontier
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

@[expose] public section

/-! Local epigraphs at regular analytic points of a convex frontier. -/
noncomputable section
namespace Wigner.Oval
open Real Filter Set Topology Wigner.Fock

variable {K : Set ℂ} {P : ℂ} {t : ℝ} {f : ℝ → ℝ}

private theorem support_cartesian (L : StrongDual ℝ ℂ) (z : ℂ) :
    L z = z.re * L 1 + z.im * L Complex.I := by
  have he : z = z.re • (1:ℂ) + z.im • Complex.I := by
    simp [Complex.real_smul]
  calc
    _ = L (z.re • (1:ℂ) + z.im • Complex.I) := congrArg L he
    _ = _ := by rw [map_add,map_smul,map_smul]; rfl

/-- Orient a support line so that the positive imaginary direction points inside. -/
theorem exists_inward_support_rotation (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hP : P ∈ frontier K) :
    ∃ t : ℝ, (∀ z : ℂ, P + planeRotation t z ∈ K → 0 ≤ z.im) ∧
      ∀ z : ℂ, P + planeRotation t z ∈ interior K → 0 < z.im := by
  obtain ⟨L,hL⟩ := geometric_hahn_banach_open_point hc.interior isOpen_interior hP.2
  have hmax : closure K ⊆ {z | L z ≤ L P} := by
    rw [← hc.closure_interior_eq_closure_of_nonempty_interior hi]
    exact closure_minimal (fun z hz => (hL z hz).le) (isClosed_le L.continuous continuous_const)
  let v := coordinate (-L Complex.I) (L 1)
  have hn : L 1 ≠ 0 ∨ L Complex.I ≠ 0 := by
    by_contra! h
    obtain ⟨Q,hQ⟩ := hi
    have hlt := hL Q hQ
    rw [support_cartesian L Q,support_cartesian L P,h.1,h.2] at hlt
    simp at hlt
  have hv : v ≠ 0 := by
    intro e
    have hr := congrArg Complex.re e
    have hi' := congrArg Complex.im e
    simp [v,coordinate] at hr hi'
    exact hn.elim (fun h => h hi') (fun h => h hr)
  have hd : 0 < L 1 ^ 2 + L Complex.I ^ 2 :=
    hn.elim (fun h => add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _))
      (fun h => add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h))
  have he (z : ℂ) : ‖v‖ * L (planeRotation v.arg z) =
      -(L 1 ^ 2 + L Complex.I ^ 2) * z.im := by
    have hrot : ‖v‖ • planeRotation v.arg z = v * z := by
      change ‖v‖ • (circleMap 0 1 v.arg * z) = _
      rw [Complex.real_smul,← mul_assoc,circleMap_zero,Complex.ofReal_one,one_mul,
        ← circleMap_zero,circleMap_zero_norm_arg]
    calc
      _ = L (‖v‖ • planeRotation v.arg z) := by rw [map_smul]; rfl
      _ = _ := by rw [hrot,support_cartesian]; simp [v,coordinate]; ring
  have hv' := norm_pos_iff.mpr hv
  refine ⟨v.arg,?_,?_⟩
  · intro z hz
    have H : L (P + planeRotation v.arg z) ≤ L P := hmax (subset_closure hz)
    rw [map_add,add_le_iff_nonpos_right] at H
    have hu := mul_nonpos_of_nonneg_of_nonpos hv'.le H
    rw [he,neg_mul,neg_nonpos] at hu
    exact nonneg_of_mul_nonneg_right hu hd
  · intro z hz
    have H := hL _ hz
    rw [map_add,add_lt_iff_neg_left] at H
    have hu := mul_neg_of_pos_of_neg hv' H
    rw [he,neg_mul,neg_neg_iff_pos] at hu
    exact pos_of_mul_pos_right hu hd.le

/-- Solve for the height of the frontier as an analytic function of the
tangential coordinate. Only the regular arc through the base point is needed. -/
theorem exists_analytic_support_graph (hK : IsClosed K)
    (hs : ∀ z : ℂ, P + planeRotation t z ∈ K → 0 ≤ z.im)
    {p : ℝ → ℂ} {a : ℝ} (hp : p a = P) (ha : AnalyticAt ℝ p a)
    (hd : deriv p a ≠ 0) (hb : ∀ᶠ u in 𝓝 a, p u ∈ frontier K) :
    ∃ f : ℝ → ℝ, AnalyticAt ℝ f 0 ∧ f 0 = 0 ∧
      (∀ᶠ x in 𝓝 0, 0 ≤ f x) ∧
      ∀ᶠ x in 𝓝 0, P + planeRotation t (coordinate x (f x)) ∈ frontier K := by
  let R := (planeRotation t).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let q := fun u => R (p u - P)
  let X := Complex.re ∘ q
  let Y := Complex.im ∘ q
  have hq : AnalyticAt ℝ q a := (R.analyticAt _).fun_comp (ha.fun_sub analyticAt_const)
  have hX : AnalyticAt ℝ X a := (Complex.reCLM.analyticAt _).comp hq
  have hY : AnalyticAt ℝ Y a := (Complex.imCLM.analyticAt _).comp hq
  have h0 : q a = 0 := by simp [q,hp]
  have hx : X a = 0 := by simp [X,h0]
  have hy : Y a = 0 := by simp [Y,h0]
  have hrec (u : ℝ) : P + planeRotation t (q u) = p u := by
    change P + planeRotation t ((planeRotation t).symm (p u - P)) = _
    rw [LinearIsometryEquiv.apply_symm_apply,add_sub_cancel]
  have hmin : IsLocalMin Y a := by
    filter_upwards [hb] with u hu
    change Y a ≤ Y u
    rw [hy]
    exact hs (q u) (by rw [hrec]; exact hK.frontier_subset hu)
  have hq' : HasDerivAt q (R (deriv p a)) a :=
    R.hasFDerivAt.comp_hasDerivAt a (ha.differentiableAt.hasDerivAt.sub_const P)
  have hY' : (R (deriv p a)).im = 0 :=
    hmin.hasDerivAt_eq_zero (Complex.imCLM.hasFDerivAt.comp_hasDerivAt a hq')
  have hX' : deriv X a ≠ 0 := by
    have he : deriv X a = (R (deriv p a)).re :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt a hq').deriv
    intro h
    apply hd
    apply (planeRotation t).symm.injective
    rw [map_zero]
    exact Complex.ext (he.symm.trans h) hY'
  let r := hX.hasStrictDerivAt.localInverse _ _ _ hX'
  have hr : AnalyticAt ℝ r 0 := hx ▸ hX.analyticAt_localInverse hX'
  have hr0 : r 0 = a := by
    rw [← hx]
    exact (hX.hasStrictDerivAt.eventually_left_inverse hX').self_of_nhds
  have he : ∀ᶠ x in 𝓝 0, X (r x) = x := by
    rw [← hx]
    exact hX.hasStrictDerivAt.eventually_right_inverse hX'
  have hg : ∀ᶠ x in 𝓝 0, P + planeRotation t (coordinate x (Y (r x))) ∈ frontier K := by
    filter_upwards [he,hr.continuousAt.eventually (hr0.symm ▸ hb)] with x hex hu
    have hc : coordinate x (Y (r x)) = q (r x) := by
      conv_lhs => lhs; rw [← hex]
      exact Complex.re_add_im _
    rwa [hc,hrec]
  refine ⟨Y ∘ r,(show AnalyticAt ℝ Y (r 0) from hr0.symm ▸ hY).comp hr,?_,?_,hg⟩
  · simpa only [Function.comp_apply,hr0] using hy
  · filter_upwards [hg] with x hx
    simpa [coordinate] using hs _ (hK.frontier_subset hx)

theorem planeRotation_combo (P : ℂ) (t x y u v : ℝ) {a b : ℝ} (he : a + b = 1) :
    a • (P + planeRotation t (coordinate x y)) +
    b • (P + planeRotation t (coordinate u v)) =
    P + planeRotation t (coordinate (a*x+b*u) (a*y+b*v)) := by
  have h : coordinate (a*x+b*u) (a*y+b*v) = a • coordinate x y + b • coordinate u v := by
    simp only [coordinate,Complex.real_smul]
    push_cast
    ring
  rw [h,map_add,map_smul,map_smul,smul_add,smul_add,add_add_add_comm,← add_smul,he,one_smul]

private theorem exists_vertical_anchor (hK : IsClosed K) (hc : Convex ℝ K)
    (hi : (interior K).Nonempty)
    (hs : ∀ z : ℂ, P + planeRotation t z ∈ interior K → 0 < z.im)
    (hb : ∀ᶠ x in 𝓝 0, P + planeRotation t (coordinate x (f x)) ∈ frontier K) :
    ∃ y : ℝ, 0 < y ∧ P + planeRotation t (coordinate 0 y) ∈ interior K := by
  obtain ⟨Q,hQ⟩ := hi
  let w := (planeRotation t).symm (Q-P)
  have he : P + planeRotation t (coordinate w.re w.im) = Q := by
    rw [coordinate,Complex.re_add_im]
    simp [w]
  have hlim : Tendsto (fun u : ℝ => -u * w.re) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((show ContinuousAt (fun u : ℝ => -u * w.re) 0 by fun_prop).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0)))
  obtain ⟨u,hu,hgu⟩ := ((show ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u from self_mem_nhdsWithin).and (hlim.eventually hb)).exists
  have hu' : 0 < u := hu
  let a := u / (u+1)
  let b := 1 / (u+1)
  have hs' : a + b = 1 := by
    unfold a b
    rw [← add_div,div_self (by positivity)]
  have h0 : a*w.re + b*(-u*w.re) = 0 := by
    unfold a b
    ring
  have hh := hc.combo_interior_self_mem_interior (he.symm ▸ hQ)
    (hK.frontier_subset hgu) (show 0 < a by unfold a; positivity)
    (show 0 ≤ b by unfold b; positivity) hs'
  rw [planeRotation_combo _ _ _ _ _ _ hs',h0] at hh
  exact ⟨_,by simpa [coordinate] using hs _ hh,hh⟩

private theorem planeRotation_vertical_combo (P : ℂ) (t x y v : ℝ)
    {a b : ℝ} (he : a + b = 1) :
    a • (P + planeRotation t (coordinate x y)) +
    b • (P + planeRotation t (coordinate x v)) =
    P + planeRotation t (coordinate x (a • y + b • v)) := by
  rw [planeRotation_combo _ _ _ _ _ _ he,← add_mul,he,one_mul]
  rfl

/-- A nearby interior point above the graph and convexity determine each
short vertical section, including the frontier value. -/
theorem support_graph_epigraph (hK : IsClosed K) (hc : Convex ℝ K)
    (hf : ContinuousAt f 0) (h0 : f 0 = 0)
    (hi : (interior K).Nonempty)
    (hs : ∀ z : ℂ, P + planeRotation t z ∈ interior K → 0 < z.im)
    (hb : ∀ᶠ x in 𝓝 0, P + planeRotation t (coordinate x (f x)) ∈ frontier K) :
    ∀ᶠ z : ℂ in 𝓝 0, P + planeRotation t z ∈ K ↔ f z.re ≤ z.im := by
  obtain ⟨y,hy,hA⟩ := exists_vertical_anchor hK hc hi hs hb
  have hA' : ∀ᶠ x in 𝓝 (0:ℝ), P + planeRotation t (coordinate x y) ∈ interior K := by
    have hcont : ContinuousAt (fun x : ℝ => P + planeRotation t (coordinate x y)) 0 := by
      unfold coordinate
      fun_prop
    exact hcont.eventually (isOpen_interior.eventually_mem hA)
  have hr : Tendsto Complex.re (𝓝 0) (𝓝 0) := by
    simpa using (Complex.continuous_re.continuousAt (x := (0:ℂ))).tendsto
  have him : ∀ᶠ z : ℂ in 𝓝 0, z.im < y :=
    Complex.continuous_im.continuousAt.eventually_lt continuousAt_const hy
  have hf' : ∀ᶠ x in 𝓝 (0:ℝ), f x < y := hf.eventually_lt continuousAt_const (by rwa [h0])
  filter_upwards [hr.eventually hb,hr.eventually hA',him,hr.eventually hf'] with z hz ha hyz hfy
  have he : coordinate z.re z.im = z := Complex.re_add_im z
  constructor
  · intro h
    apply le_of_not_gt
    intro hn
    obtain ⟨a,b,ha',hb',hs',h'⟩ := Ioo_subset_openSegment (show f z.re ∈ Ioo z.im y from ⟨hn,hfy⟩)
    have hmem := hc.combo_self_interior_mem_interior
      (show P + planeRotation t (coordinate z.re z.im) ∈ K by rwa [he]) ha ha'.le hb' hs'
    rw [planeRotation_vertical_combo _ _ _ _ _ hs',h'] at hmem
    exact hz.2 hmem
  · intro h
    obtain ⟨a,b,ha',hb',hs',h'⟩ := Icc_subset_segment (show z.im ∈ Icc (f z.re) y from ⟨h,hyz.le⟩)
    have hmem := hc (hK.frontier_subset hz) (interior_subset ha) ha' hb' hs'
    rwa [planeRotation_vertical_combo _ _ _ _ _ hs',h',he] at hmem

/-- A real analytic regular arc in the frontier through each frontier point.
There is no assumption on curvature or on coverage by the arc. -/
def HasRegularAnalyticArcs (K : Set ℂ) : Prop :=
  ∀ P ∈ frontier K, ∃ (p : ℝ → ℂ) (a : ℝ),
    p a = P ∧ AnalyticAt ℝ p a ∧ deriv p a ≠ 0 ∧ ∀ᶠ u in 𝓝 a, p u ∈ frontier K

theorem HasRegularAnalyticArcs.support_epigraph (harc : HasRegularAnalyticArcs K)
    (hK : IsClosed K) (hc : Convex ℝ K) (hi : (interior K).Nonempty) (hP : P ∈ K)
    (hs : ∀ z : ℂ, P + planeRotation t z ∈ K → 0 ≤ z.im)
    (hi' : ∀ z : ℂ, P + planeRotation t z ∈ interior K → 0 < z.im) :
    ∃ f : ℝ → ℝ, AnalyticAt ℝ f 0 ∧ f 0 = 0 ∧ (∀ᶠ x in 𝓝 0, 0 ≤ f x) ∧
      (∀ᶠ x in 𝓝 0, P + planeRotation t (coordinate x (f x)) ∈ frontier K) ∧
      ∀ᶠ z : ℂ in 𝓝 0, P + planeRotation t z ∈ K ↔ f z.re ≤ z.im := by
  have hf : P ∈ frontier K := by
    refine ⟨subset_closure hP,fun h => ?_⟩
    exact (lt_irrefl (0:ℝ)) (hi' 0 (by simpa using h))
  obtain ⟨p,a,hp,ha,hd,hb⟩ := harc P hf
  obtain ⟨f,hf',h0,hn,hg⟩ := exists_analytic_support_graph hK hs hp ha hd hb
  exact ⟨f,hf',h0,hn,hg,support_graph_epigraph hK hc hf'.continuousAt h0 hi hi' hg⟩

#print axioms exists_inward_support_rotation
#print axioms exists_analytic_support_graph
#print axioms support_graph_epigraph
#print axioms HasRegularAnalyticArcs.support_epigraph
end Wigner.Oval
