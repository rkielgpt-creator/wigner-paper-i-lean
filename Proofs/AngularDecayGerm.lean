module
public import AngularDecayAbel
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

@[expose] public section

/-!
A continuous function is determined locally by compactly supported
Schwartz tests. The two physical Abel limits then force the averaged
correction to vanish on a neighborhood of the origin.
-/

noncomputable section
namespace Wigner.Strip.Interior
open Real Set MeasureTheory Filter Topology Metric Wigner.Fock
open scoped SchwartzMap

/-- The fundamental lemma with complex Schwartz tests on an arbitrary
open set. The real test functions are included by complexification. -/
theorem eqOn_zero_of_schwartz_tests {U : Set ℂ} {b : ℂ → ℂ}
    (hU : IsOpen U) (hf : ContinuousOn b U)
    (ht : ∀ φ : 𝓢(ℂ, ℂ), HasCompactSupport ⇑φ → tsupport ⇑φ ⊆ U →
      (∫ z, b z * φ z) = 0) : EqOn b (fun _ => 0) U := by
  have he : b =ᵐ[volume.restrict U] fun _ => 0 := by
    rw [EventuallyEq, ae_restrict_iff' hU.measurableSet]
    apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hf.locallyIntegrableOn hU.measurableSet)
    intro g hg hc hs
    have hc' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hc.comp_left rfl
    have hs' : tsupport (Complex.ofRealCLM ∘ g) ⊆ U := (tsupport_comp_subset rfl g).trans hs
    let φ := hc'.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg)
    refine Eq.trans ?_ (ht φ hc' hs')
    apply integral_congr_ae
    filter_upwards with z
    rw [Complex.real_smul, mul_comm]
    rfl
  exact Measure.eqOn_open_of_ae_eq he hU hf continuousOn_const

/-- A common core interval in all physical projections is automatic
when the plane mask contains a ball about the origin. -/
private theorem common_interval {K : Set ℂ} {r : ℝ} {a b : ℝ → ℝ}
    (hr : 0 < r) (hK : ball 0 r ⊆ K)
    (hp : ∀ t, lineProjection t '' K ⊆ Icc (a t) (b t)) (t : ℝ) :
    a t ≤ -(r / 2) ∧ r / 2 ≤ b t := by
  have h (x : ℝ) (hx : |x| < r) : x ∈ Icc (a t) (b t) := by
    apply hp t
    exact ⟨ray t x 0, hK (by simpa [ray, coordinate] using hx), lineProjection_ray _ _ _⟩
  exact ⟨(h _ (abs_lt.mpr ⟨by linarith, by linarith⟩)).1,
    (h _ (abs_lt.mpr ⟨by linarith, by linarith⟩)).2⟩

/-- Open zero germ for the actual physical cutoff average, using chord
factorizations with common collars. No prior support assertion about
the average or pointwise uniform Abel estimate is required. -/
theorem angular_zero_germ {K : Set ℂ} {R δ ε : ℝ} {a b : ℝ → ℝ} {g : ℝ → ℂ → ℂ}
    (hk : IsCompact K) (h0 : (0 : ℂ) ∈ interior K)
    (hc : ∀ t, ∃ V W, RampChart R δ ε V W K t (a t) (b t) (g t))
    (hp : ∀ t, lineProjection t '' K ⊆ Icc (a t) (b t))
    (hf : ContinuousOn (fun p : ℝ × ℝ => interiorF (g p.1) (a p.1) (b p.1) p.2)
      {p | |p.2| ≤ R}) :
    ∀ᶠ z : ℂ in 𝓝 0, ridgeAverage (cutGamma R a b g) z = 0 := by
  obtain ⟨r, hr, hK⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have hcore := common_interval hr hK hp
  have hi (t : ℝ) : Ioo (-(r / 2)) (r / 2) ⊆ Ioo (a t) (b t) :=
    Ioo_subset_Ioo (hcore t).1 (hcore t).2
  obtain ⟨_, _, h₀⟩ := hc 0
  have hR : r / 2 ≤ R := (hcore 0).2.trans h₀.right
  have hw : ContinuousOn (cutGamma R a b g) {p | |p.2| ≤ R} :=
    hf.congr (fun _ hx => ite_eq_left hx)
  have hcont := (ridgeAverage_continuousOn_ball hw).mono (ball_subset_ball hR)
  have he : EqOn (ridgeAverage (cutGamma R a b g)) (fun _ => 0) (ball 0 (r / 2)) := by
    apply eqOn_zero_of_schwartz_tests isOpen_ball hcont
    intro φ _ hs
    have heq := tendsto_nhds_unique (abelTest_cut_limit hk hc hp hf hi hs)
      (abelTest_mask_limit hk hc hs)
    refine heq.trans ?_
    have hsub := hs.trans ((ball_subset_ball (by linarith : r / 2 ≤ r)).trans hK)
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro z hz
    by_contra hn
    exact hz (hsub (subset_closure (Function.mem_support.mpr hn)))
  filter_upwards [ball_mem_nhds (0 : ℂ) (show 0 < r / 2 by positivity)] with z hz
  exact he hz

#print axioms eqOn_zero_of_schwartz_tests
#print axioms angular_zero_germ

end Wigner.Strip.Interior
