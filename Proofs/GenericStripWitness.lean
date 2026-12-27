module
public import GenericStripTopology
public import ChordBoundary

@[expose] public section

/-! Account 5. Physical realizations for PR #1, generic.tex, bp:generic.
The compact radial membership argument uses PR #4's ChordBody and ChordBoundary.
The signed high-mode test is GenericStripDensity and the norm estimate is
GenericStripTopology. We use the actual localization operator at Planck scale one. -/
noncomputable section
namespace Wigner.Oval
open Real Set Filter Topology MeasureTheory Wigner.Fock Wigner.Strip.Chord Wigner.Strip.Interior
open scoped Pointwise

private theorem generic_radial_mask {f : ℂ → ℂ}
    (hp : Function.Periodic f (2 * (π : ℂ))) (hpos : ∀ t : ℝ, 0 < (f t).re) :
    HasRadialMask (radialBody f) (fun t => (f t).re) := by
  refine ⟨fun t => (hpos t).le, ?_⟩
  intro t x hx
  rw [show circleMap 0 x t = (x:ℂ) * circleMap 0 1 t by simp [circleMap_zero]]
  refine ⟨radius_le_of_mem_radialBody hp hpos hx, fun h => ?_⟩
  refine ⟨t, x / (f t).re, ⟨(div_pos hx (hpos t)).le,(div_le_one (hpos t)).mpr h⟩,?_⟩
  rw [polarPoint, ← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ (hpos t).ne']

/-- The actual filled mask for a continuous, positive periodic real profile. -/
theorem generic_compact_radial_realization {r : ℝ → ℝ}
    (hc : Continuous r) (hp : Function.Periodic r (2*π)) (hr : ∀ t, 0 < r t) :
    let K := radialBody (fun z => (r z.re : ℂ))
    IsCompact K ∧ HasRadialMask K r := by
  let f : ℂ → ℂ := fun z => ↑(r z.re)
  have hfp : Function.Periodic f (2 * (π : ℂ)) := by
    intro z
    unfold f
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.add_re, Complex.ofReal_re, hp z.re]
  have hfc : Continuous (fun t : ℝ => (f t).re) := hc
  exact ⟨isCompact_radialBody hfp hfc, generic_radial_mask hfp hr⟩

/-- The filled set depends only on the real trace. -/
theorem generic_radialBody_trace (G : ℂ → ℂ) :
    radialBody (fun z => ((G (z.re : ℂ)).re : ℂ)) = radialBody G := by
  simp only [radialBody, polarPoint, Complex.ofReal_re]

/-- Strict upper spectral excess yields a normalized Wigner violation. -/
theorem generic_positive_excess_unit_wave {K : Set ℂ} (hK : IsCompact K)
    (he : 0 < localizationExcess (h := 1) zero_lt_one hK) :
    ∃ f : WaveSpace, ‖f‖ = 1 ∧ 1 < (∫ z in K, wignerLp 1 f f z).re := by
  have hex : ∃ f : WaveSpace, ‖f‖^2 < (inner ℂ f (localization (h:=1) zero_lt_one hK f)).re := by
    by_contra! h
    exact he.not_ge (localizationExcess_le zero_lt_one hK le_rfl (fun f => by simpa using h f))
  obtain ⟨f,hf⟩ := hex
  have hne : f ≠ 0 := by intro h; simp [h] at hf
  have hn := norm_pos_iff.mpr hne
  refine ⟨(‖f‖⁻¹ : ℝ) • f, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hn.ne']
  rw [← localization_inner zero_lt_one hK, ContinuousLinearMap.map_smul_of_tower,
    inner_smul_left_eq_star_smul, starRingEnd_apply, star_trivial, inner_smul_right_eq_smul,
    Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← sq, inv_pow, lt_inv_mul_iff₀ (by positivity), mul_one]
  exact hf

/-- The holomorphic perturbation of the actual radius, with signed coefficient a. -/
def genericPerturbation (F : ℂ → ℂ) (k : ℕ) (a : ℝ) (z : ℂ) : ℂ :=
  F z + (a : ℂ) * Complex.cos (k * z)

theorem generic_perturbation_real (F : ℂ → ℂ) (k : ℕ) (a t : ℝ) :
    genericPerturbation F k a t = F t + ↑(a * cos ((k:ℝ)*t)) := by
  unfold genericPerturbation
  push_cast
  rfl

theorem generic_perturbation_periodic {F : ℂ → ℂ} {s : ℝ}
    (hp : ∀ z : ℂ, |z.im| < s → F (z + 2*π) = F z) (k : ℕ) (a : ℝ) :
    ∀ z : ℂ, |z.im| < s →
      genericPerturbation F k a (z + 2*π) = genericPerturbation F k a z := by
  intro z hz
  rw [genericPerturbation, genericPerturbation, hp z hz, mul_add, Complex.cos_add_nat_mul_two_pi]

theorem generic_perturbation_holomorphic {F : ℂ → ℂ} {s : ℝ}
    (hf : DifferentiableOn ℂ F {z : ℂ | |z.im| < s}) (k : ℕ) (a : ℝ) :
    DifferentiableOn ℂ (genericPerturbation F k a) {z : ℂ | |z.im| < s} :=
  hf.add (((differentiableOn_id.const_mul (k:ℂ)).ccos).const_mul (a:ℂ))

theorem generic_trace_periodic {F : ℂ → ℂ} {s : ℝ} (hs : 0 < s)
    (hp : ∀ z : ℂ, |z.im| < s → F (z + 2*π) = F z) :
    Function.Periodic (fun t : ℝ => (F t).re) (2*π) := by
  intro t
  push_cast
  rw [hp _ (by simpa using hs)]

theorem generic_trace_continuous {F : ℂ → ℂ} {s : ℝ} (hs : 0 < s)
    (hf : DifferentiableOn ℂ F {z : ℂ | |z.im| < s}) :
    Continuous (fun t : ℝ => (F t).re) := by
  have ho : IsOpen {z : ℂ | |z.im| < s} := isOpen_lt Complex.continuous_im.abs continuous_const
  exact continuous_iff_continuousAt.mpr (fun t =>
    ((hf.differentiableAt (ho.mem_nhds (show (t:ℂ) ∈ {z : ℂ | |z.im| < s} by
      simpa using hs))).hasDerivAt.real_of_complex).continuousAt)

/-- A physical violation includes both the upper spectral edge and a normalized wave. -/
def GenericPhysicalWitness (F : ℂ → ℂ) (R : ℝ) : Prop :=
  0 < R ∧ (∀ t : ℝ, 0 < (F t).re) ∧ HasRadialMask (radialBody F) (fun t => (F t).re) ∧
    ∃ hK : IsCompact (radialBody F),
      0 < localizationExcess (h := 1) zero_lt_one (hK.smul R) ∧
      ∃ f : WaveSpace, ‖f‖ = 1 ∧ 1 < (∫ z in R • radialBody F, wignerLp 1 f f z).re

/-- For every sufficiently large mode, one of the two signed perturbations has
a strict physical witness at the stated dilation. There is no assumed radial mask,
upper bound on the real trace, or global periodicity off the strip. -/
theorem generic_eventual_physical_witness {s : ℝ} {F : ℂ → ℂ}
    (hs : 0 < s)
    (hper : ∀ z : ℂ, |z.im| < s → F (z + 2*π) = F z)
    (hf : DifferentiableOn ℂ F {z : ℂ | |z.im| < s})
    (hreal : ∀ t : ℝ, (F t).im = 0) (hpos : ∀ t : ℝ, 0 < (F t).re) :
    ∃ m : ℝ, 0 < m ∧ IsLeast (range fun t : ℝ => (F t).re) m ∧
      ∀ (N ε : ℝ), 0 < ε → ∀ᶠ k : ℕ in atTop,
        N < √((k:ℝ)/m^2) ∧
        ∃ a : ℝ, (a = -genericAmplitude k ∨ a = genericAmplitude k) ∧
          (∀ z : ℂ, |z.im| ≤ log 2 / 2 → ‖genericPerturbation F k a z - F z‖ < ε) ∧
          GenericPhysicalWitness (genericPerturbation F k a) √((k:ℝ)/m^2) := by
  have hp := generic_trace_periodic hs hper
  have hc := generic_trace_continuous hs hf
  obtain ⟨M,hM⟩ := (hp.compact_of_continuous two_pi_pos.ne' hc).bddAbove
  obtain ⟨m,hm,hmin,hsign⟩ := generic_eventual_sign_excess hs hper hf hreal hpos
    (M := M) (fun t => hM (mem_range_self t))
  have hlarge : Tendsto (fun k : ℕ => √((k:ℝ)/m^2)) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const (by positivity))
  refine ⟨m,hm,hmin,?_⟩
  intro N ε hε
  filter_upwards [hsign,hlarge.eventually_gt_atTop (max N 0),
    generic_critical_uniform_eventually (lt_min hε hm)] with k hsg hR hsmall
  obtain ⟨a,ha,hstrict⟩ := hsg
  let G := genericPerturbation F k a
  have hsml (z : ℂ) (hz : |z.im| ≤ log 2 / 2) : ‖G z - F z‖ < min ε m := by
    unfold G genericPerturbation
    rw [add_sub_cancel_left]
    rcases ha with h | h
    · rw [h, Complex.ofReal_neg, neg_mul, norm_neg]
      exact hsmall z hz
    · rw [h]
      exact hsmall z hz
  have hgp (t : ℝ) : 0 < (G t).re := by
    have ht : |(t:ℂ).im| ≤ log 2 / 2 := by
      simpa using (half_pos (log_pos (by norm_num : (1:ℝ) < 2))).le
    have h := (Complex.abs_re_le_norm (G t - F t)).trans_lt (lt_min_iff.mp (hsml t ht)).2
    rw [Complex.sub_re] at h
    have ht' : m ≤ (F t).re := hmin.2 (mem_range_self t)
    linarith only [(abs_lt.mp h).1,ht']
  have hgc := generic_trace_continuous hs (generic_perturbation_holomorphic hf k a)
  have hgr := generic_trace_periodic hs (generic_perturbation_periodic hper k a)
  have hbody := generic_compact_radial_realization (r := fun t : ℝ => (G t).re) hgc hgr hgp
  dsimp only at hbody
  rw [generic_radialBody_trace] at hbody
  obtain ⟨hK,hmask⟩ := hbody
  obtain ⟨hN,hR'⟩ := max_lt_iff.mp hR
  have htrace : (fun t : ℝ => (G t).re) = fun t : ℝ => (F t).re + a * cos ((k:ℝ)*t) := by
    funext t
    rw [show G t = _ from generic_perturbation_real F k a t, Complex.add_re, Complex.ofReal_re]
  have hrealMask := hmask
  rw [htrace] at hrealMask
  have hdil := hrealMask.smul hR'
  have hE := hstrict _ (hK.smul √((k:ℝ)/m^2)) hdil
  exact ⟨hN, a, ha, fun z hz => (lt_min_iff.mp (hsml z hz)).1,
    hR', hgp, hmask, hK, hE, generic_positive_excess_unit_wave _ hE⟩

#print axioms generic_compact_radial_realization
#print axioms generic_positive_excess_unit_wave
#print axioms generic_eventual_physical_witness

end Wigner.Oval
