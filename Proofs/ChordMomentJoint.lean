module
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import ChordMoment
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section

/-!
# Joint analytic dependence of the annular chord integrals

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team, following the planar
chapter team's argument in `research/manuscript/planar/strip.tex` lines
82-107 at 917b7d15a144a88635255775a3778744661b182d.

Apply Cauchy's formula in the direction variable with values in the
Banach algebra of continuous functions on a boundary circle. Division
there is analytic at each invertible denominator, and integration is a
continuous linear functional. This avoids choosing either moving root.
-/

open Set Metric Filter
open scoped Topology NNReal
noncomputable section
namespace Wigner.Strip.Chord

variable {U V S : Set ℂ} {r R : ℝ} {X Y : ℂ → ℂ → ℂ}

/-- The w derivative is obtained by applying the total derivative to (0,1). -/
lemma analyticOnNhd_deriv_right {T : Set (ℂ × ℂ)}
    (hX : AnalyticOnNhd ℂ (Function.uncurry X) T) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ => deriv (X p.1) p.2) T := by
  intro p hp
  let L := ContinuousLinearMap.apply ℂ ℂ ((0, 1) : ℂ × ℂ)
  refine ((L.analyticAt _).comp (hX p hp).fderiv).congr ?_
  filter_upwards [(hX p hp).eventually_analyticAt] with q hq
  exact (hq.differentiableAt.hasFDerivAt.comp_hasDerivAt q.2
    ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2))).deriv.symm

private lemma map_circleIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {f : ℂ → E} {c : ℂ} (L : E →L[ℂ] ℂ) (hf : CircleIntegrable f c R) :
    L (circleIntegral f c R) = circleIntegral (fun z => L (f z)) c R := by
  unfold circleIntegral
  rw [← L.intervalIntegral_comp_comm hf.out]
  simp only [map_smul]

/-- Analyticity in the uniform norm on a compact set of contour points. -/
private lemma analytic_slices [CompactSpace S] (hU : IsOpen U)
    (hX : AnalyticOnNhd ℂ (Function.uncurry X) (U ×ˢ S)) :
    ∃ g : ℂ → C(S, ℂ), AnalyticOnNhd ℂ g U ∧ ∀ t ∈ U, ∀ w : S, g t w = X t w := by
  classical
  have hc (t : ℂ) (ht : t ∈ U) : ContinuousOn (X t) S :=
    (hX.curry_right (x := t)).continuousOn.mono fun _ hw => ⟨ht, hw⟩
  let g (t : ℂ) : C(S, ℂ) :=
    if ht : t ∈ U then ⟨_, continuousOn_iff_continuous_domRestrict.mp (hc t ht)⟩ else 0
  have he (t : ℂ) (ht : t ∈ U) (w : S) : g t w = X t w := by
    rw [show g t = _ from dite_eq_left ht]
    rfl
  have hg : ContinuousOn g U := by
    apply ContinuousMap.continuousOn_of_continuousOn_uncurry
    have h : Continuous (fun p : ℂ × S => (p.1, (p.2 : ℂ))) :=
      continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
    exact (hX.continuousOn.comp (s := U ×ˢ (univ : Set S)) h.continuousOn
      (fun p hp => ⟨hp.1, p.2.property⟩)).congr fun p hp => he _ hp.1 _
  refine ⟨g, ?_, he⟩
  intro t ht
  obtain ⟨ρ, hρ, hsub⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds ht)
  have hcirc : ContinuousOn g (sphere t ρ) := hg.mono (sphere_subset_closedBall.trans hsub)
  have hC := hasFPowerSeriesOn_cauchy_integral (R := ⟨ρ, hρ.le⟩)
    (hcirc.circleIntegrable hρ.le) (by exact hρ)
  refine hC.analyticAt.congr (eventually_of_mem (ball_mem_nhds t hρ) ?_)
  intro s hs
  have hn (z : ℂ) (hz : z ∈ sphere t ρ) : z - s ≠ 0 := by
    apply sub_ne_zero.mpr
    rintro rfl
    exact (mem_ball.mp hs).ne (mem_sphere.mp hz)
  have hi : CircleIntegrable (fun z => (z - s)⁻¹ • g z) t ρ :=
    ContinuousOn.circleIntegrable hρ.le
      (((continuousOn_id.sub continuousOn_const).inv₀ hn).smul hcirc)
  ext w
  let L : C(S, ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ w
  have hd : DifferentiableOn ℂ (fun z => X z w) U :=
    (hX.curry_left (y := w.val)).differentiableOn.mono fun _ hz => ⟨hz, w.property⟩
  change L ((2 * Real.pi * Complex.I : ℂ)⁻¹ •
    circleIntegral (fun z => (z - s)⁻¹ • g z) t ρ) = g s w
  rw [map_smul, map_circleIntegral L hi, he _ (hsub (ball_subset_closedBall hs)),
    ← (hd.diffContOnCl_ball hsub).two_pi_i_inv_smul_circleIntegral_sub_inv_smul hs]
  congr 1
  apply circleIntegral.integral_congr hρ.le
  intro z hz
  simp only [map_smul]
  exact congrArg ((z - s)⁻¹ • ·) (he z (hsub (sphere_subset_closedBall hz)) w)

/-- The integral depends continuously and linearly on the boundary values. -/
private lemma circle_functional (hR : 0 ≤ R) :
    ∃ L : C(sphere (0 : ℂ) R, ℂ) →L[ℂ] ℂ,
      ∀ (f : C(sphere (0 : ℂ) R, ℂ)) (g : ℂ → ℂ),
        (∀ w : sphere (0 : ℂ) R, f w = g w) → L f = circleIntegral g 0 R := by
  classical
  let S := sphere (0 : ℂ) R
  let extF (f : C(S, ℂ)) (z : ℂ) : ℂ := if hz : z ∈ S then f ⟨z, hz⟩ else 0
  have he (f : C(S, ℂ)) (z : ℂ) (hz : z ∈ S) : extF f z = f ⟨z, hz⟩ := dite_eq_left hz
  have hi (f : C(S, ℂ)) : CircleIntegrable (extF f) 0 R := by
    apply ContinuousOn.circleIntegrable hR
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact f.continuous.congr fun z => (he f z z.property).symm
  let l : C(S, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => circleIntegral (extF f) 0 R
      map_add' := by
        intro f g
        rw [← circleIntegral.integral_add (hi f) (hi g)]
        apply circleIntegral.integral_congr hR
        intro z hz
        simp [extF, show z ∈ S from hz]
      map_smul' := by
        intro a f
        rw [RingHom.id_apply, ← circleIntegral.integral_smul]
        apply circleIntegral.integral_congr hR
        intro z hz
        simp [show z ∈ S from hz] }
  have hb (f : C(S, ℂ)) : ‖l f‖ ≤ 2 * Real.pi * R * ‖f‖ := by
    refine circleIntegral.norm_integral_le_of_norm_le_const (f := extF f) hR ?_
    intro z hz
    rw [he f z hz]
    exact f.norm_coe_le_norm _
  refine ⟨l.mkContinuous _ hb, ?_⟩
  intro f g hg
  apply circleIntegral.integral_congr (f := extF f) hR
  intro z hz
  exact (he f z hz).trans (hg ⟨z, hz⟩)

private lemma circleMoment_analyticOnNhd (hR : 0 ≤ R) (hU : IsOpen U) (hV : IsOpen V)
    (hX : AnalyticOnNhd ℂ (Function.uncurry X) (U ×ˢ sphere 0 R))
    (hY : AnalyticOnNhd ℂ (Function.uncurry Y) (U ×ˢ sphere 0 R))
    (hsep : ∀ t ∈ U, ∀ x ∈ V, ∀ w ∈ sphere 0 R, X t w - x ≠ 0) (j : ℕ) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ =>
      circleIntegral (momentIntegrand (X p.1) (Y p.1) j p.2) 0 R) (U ×ˢ V) := by
  let S := sphere (0 : ℂ) R
  obtain ⟨A, hA, ea⟩ := analytic_slices hU hX
  obtain ⟨B, hB, eb⟩ := analytic_slices hU hY
  obtain ⟨D, hD, ed⟩ := analytic_slices (X := fun t => deriv (X t)) hU
    (analyticOnNhd_deriv_right hX)
  obtain ⟨L, hL⟩ := circle_functional hR
  let F (p : ℂ × ℂ) : C(S, ℂ) := A p.1 - p.2 • (1 : C(S, ℂ))
  have ef (p : ℂ × ℂ) (hp : p ∈ U ×ˢ V) (w : S) : F p w = X p.1 w - p.2 := by
    simp [F, ea _ hp.1]
  have hu (p : ℂ × ℂ) (hp : p ∈ U ×ˢ V) : IsUnit (F p) := by
    refine (ContinuousMap.isUnit_iff_forall_ne_zero _).mpr fun w => ?_
    rw [ef _ hp]
    exact hsep _ hp.1 _ hp.2 _ w.property
  intro p hp
  have hF : AnalyticAt ℂ F p :=
    ((hA _ hp.1).fun_comp analyticAt_fst).fun_sub (analyticAt_snd.fun_smul analyticAt_const)
  have hI := (analyticOnNhd_inverse (𝕜 := ℂ) _ (hu p hp)).fun_comp hF
  have hN : AnalyticAt ℂ (fun q : ℂ × ℂ => B q.1 ^ j * D q.1) p :=
    (((hB _ hp.1).fun_pow j).fun_mul (hD _ hp.1)).fun_comp analyticAt_fst
  refine ((L.analyticAt _).fun_comp (hN.fun_mul hI)).congr ?_
  filter_upwards [(hU.prod hV).mem_nhds hp] with q hq
  apply hL
  intro w
  have hmul := congrArg (fun f : C(S, ℂ) => f w) (Ring.inverse_mul_cancel (F q) (hu q hq))
  have hinv : Ring.inverse (F q) w = (X q.1 w - q.2)⁻¹ := by
    rw [← one_div, eq_div_iff (hsep _ hq.1 _ hq.2 _ w.property), ← ef q hq w]
    exact hmul
  simp only [mul_apply, pow_apply, eb _ hq.1, ed _ hq.1, hinv, momentIntegrand, div_eq_mul_inv]

/-- Joint holomorphy of the actual contour moments in direction and projection.
Analyticity of X and Y is required only near the boundary circles. No
derivative or power-sum regularity assumption is imposed separately. -/
theorem annulusMoment_analyticOnNhd (hr : 0 ≤ r) (hR : 0 ≤ R) (hU : IsOpen U) (hV : IsOpen V)
    (hX : AnalyticOnNhd ℂ (Function.uncurry X) (U ×ˢ (sphere 0 r ∪ sphere 0 R)))
    (hY : AnalyticOnNhd ℂ (Function.uncurry Y) (U ×ˢ (sphere 0 r ∪ sphere 0 R)))
    (hsep : ∀ t ∈ U, ∀ x ∈ V, ∀ w ∈ sphere 0 r ∪ sphere 0 R, X t w - x ≠ 0) (j : ℕ) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ => annulusMoment r R (X p.1) (Y p.1) j p.2) (U ×ˢ V) := by
  have houter := circleMoment_analyticOnNhd hR hU hV
    (hX.mono (prod_mono_right subset_union_right)) (hY.mono (prod_mono_right subset_union_right))
    (fun t ht x hx w hw => hsep t ht x hx w (Or.inr hw)) j
  have hinner := circleMoment_analyticOnNhd hr hU hV
    (hX.mono (prod_mono_right subset_union_left)) (hY.mono (prod_mono_right subset_union_left))
    (fun t ht x hx w hw => hsep t ht x hx w (Or.inl hw)) j
  intro p hp
  exact (analyticAt_const (v := (2 * Real.pi * Complex.I : ℂ)⁻¹)).fun_smul
    ((houter p hp).fun_sub (hinner p hp))

end Wigner.Strip.Chord
