module
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-! Account 5 adaptation of the Wigner Lean team's ChordMomentJoint.lean
at 91394018088d09359bc784962cff6658747d0dbb. The slice and circle
functionals below generalize their contour proof to continuous parameters.
They are used to integrate jointly analytic functions along real intervals. -/
open Set Metric Filter MeasureTheory
open scoped Topology NNReal
noncomputable section
namespace Wigner.Strip.Interior
variable {U V : Set ℂ} {R : ℝ}
private lemma map_circleIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {f : ℂ → E} {c : ℂ} (L : E →L[ℂ] ℂ) (hf : CircleIntegrable f c R) :
    L (circleIntegral f c R) = circleIntegral (fun z => L (f z)) c R := by
  unfold circleIntegral
  rw [← L.intervalIntegral_comp_comm hf.out]
  simp only [map_smul]

/-- Analyticity in the uniform norm on a compact set of contour points. -/
lemma analytic_slices {S : Type*} [TopologicalSpace S] [CompactSpace S]
    (hU : IsOpen U) (X : ℂ → S → ℂ)
    (hx : ContinuousOn (Function.uncurry X) (U ×ˢ univ))
    (hdiff : ∀ w, DifferentiableOn ℂ (fun z => X z w) U) :
    ∃ g : ℂ → C(S, ℂ), AnalyticOnNhd ℂ g U ∧ ∀ t ∈ U, ∀ w, g t w = X t w := by
  classical
  have hc (t : ℂ) (ht : t ∈ U) : Continuous (X t) :=
    continuousOn_univ.mp (hx.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => ⟨ht, trivial⟩))
  let g (t : ℂ) : C(S, ℂ) := if ht : t ∈ U then ⟨_, hc t ht⟩ else 0
  have he (t : ℂ) (ht : t ∈ U) (w : S) : g t w = X t w := by
    rw [show g t = _ from dite_eq_left ht]
    rfl
  have hg : ContinuousOn g U := by
    apply ContinuousMap.continuousOn_of_continuousOn_uncurry
    exact hx.congr fun p hp => he _ hp.1 _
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
  have hd := hdiff w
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
private lemma circle_functional (c : ℂ) (hR : 0 ≤ R) :
    ∃ L : C(sphere c R, ℂ) →L[ℂ] ℂ,
      ∀ (f : C(sphere c R, ℂ)) (g : ℂ → ℂ),
        (∀ w : sphere c R, f w = g w) → L f = circleIntegral g c R := by
  classical
  let S := sphere c R
  let extF (f : C(S, ℂ)) (z : ℂ) : ℂ := if hz : z ∈ S then f ⟨z, hz⟩ else 0
  have he (f : C(S, ℂ)) (z : ℂ) (hz : z ∈ S) : extF f z = f ⟨z, hz⟩ := dite_eq_left hz
  have hi (f : C(S, ℂ)) : CircleIntegrable (extF f) c R := by
    apply ContinuousOn.circleIntegrable hR
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact f.continuous.congr fun z => (he f z z.property).symm
  let l : C(S, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => circleIntegral (extF f) c R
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


/-- Separate holomorphy and continuity give a joint analytic germ. -/
lemma joint {H : ℂ × ℂ → ℂ} (hU : IsOpen U) (hV : IsOpen V)
    (hc : ContinuousOn H (U ×ˢ V))
    (ht : ∀ x ∈ V, DifferentiableOn ℂ (fun t => H (t,x)) U)
    (hx : ∀ t ∈ U, DifferentiableOn ℂ (fun x => H (t,x)) V) :
    AnalyticOnNhd ℂ H (U ×ˢ V) := by
  intro p hp
  let c := p.2
  obtain ⟨r, hr, hs⟩ := nhds_basis_closedBall.mem_iff.mp (hV.mem_nhds hp.2)
  let S := sphere c r
  have hS : S ⊆ V := sphere_subset_closedBall.trans hs
  obtain ⟨A,hA,ea⟩ := analytic_slices hU (fun t (w : S) => H (t,w))
    (hc.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)).continuousOn
      (fun q hq => ⟨hq.1,hS q.2.property⟩)) (fun w => ht _ (hS w.property))
  obtain ⟨L,hL⟩ := circle_functional c hr.le
  let idS : C(S, ℂ) := ⟨Subtype.val, continuous_subtypeVal⟩
  let F (q : ℂ × ℂ) := idS - q.2 • (1 : C(S,ℂ))
  have ef (q : ℂ × ℂ) (w : S) : F q w = w.val - q.2 := by simp [F, idS]
  have hn (q : ℂ × ℂ) (hq : q.2 ∈ ball c r) (w : S) : w.val - q.2 ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    exact (mem_ball.mp hq).ne (h ▸ mem_sphere.mp w.property : dist q.2 c = r)
  have hu (q : ℂ × ℂ) (hq : q.2 ∈ ball c r) : IsUnit (F q) :=
    (ContinuousMap.isUnit_iff_forall_ne_zero _).mpr fun w => by rw [ef]; exact hn q hq w
  have hF : AnalyticAt ℂ F p := analyticAt_const.fun_sub (analyticAt_snd.fun_smul analyticAt_const)
  have hI := (analyticOnNhd_inverse (𝕜 := ℂ) _ (hu p (mem_ball_self hr))).fun_comp hF
  have hB := hI.fun_mul ((hA _ hp.1).fun_comp (analyticAt_fst (p := p)))
  let d := (2 * Real.pi * Complex.I : ℂ)⁻¹
  refine (analyticAt_const (v := d) |>.fun_smul ((L.analyticAt _).fun_comp hB)).congr ?_
  filter_upwards [(hU.prod (isOpen_ball (x := c) (ε := r))).mem_nhds
    (show p ∈ U ×ˢ ball c r from ⟨hp.1, mem_ball_self hr⟩)] with q hq
  change d • L _ = H (q.1,q.2)
  refine Eq.trans ?_ (((hx q.1 hq.1).diffContOnCl_ball hs).two_pi_i_inv_smul_circleIntegral_sub_inv_smul hq.2)
  congr 1
  apply hL
  intro w
  have hm := congrArg (fun f : C(S, ℂ) => f w) (Ring.inverse_mul_cancel (F q) (hu q hq.2))
  have hinv : Ring.inverse (F q) w = (w.val - q.2)⁻¹ := by
    rw [← one_div, eq_div_iff (hn q hq.2 w), ← ef q w]
    exact hm
  simp only [mul_apply, hinv, ea _ hq.1, smul_eq_mul]
#print axioms joint
end Wigner.Strip.Interior
