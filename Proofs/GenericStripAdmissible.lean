module
public import GenericStripCurvature
public import ChordConvex

@[expose] public section

/-! Account 5. The admissible strip and its actual filled bodies in PR #1,
generic.tex. Geometry uses PR #4's supporting-line and boundary theorems.
Only the values on the strip are required to be periodic. -/
noncomputable section
namespace Wigner.Oval
open Set Real Filter Wigner.Fock Wigner.Strip.Chord Wigner.Strip.Interior
open scoped Pointwise

/-- Membership in V_s for a representative on ℂ, with the open strip convention. -/
structure GenericStripAdmissible (s : ℝ) (F : ℂ → ℂ) : Prop where
  bounded : ∃ M : ℝ, ∀ z : ℂ, |z.im| < s → ‖F z‖ ≤ M
  periodic : ∀ z : ℂ, |z.im| < s → F (z + 2*π) = F z
  holomorphic : DifferentiableOn ℂ F {z : ℂ | |z.im| < s}
  real_on_real : ∀ t : ℝ, (F t).im = 0
  polar : GenericPolarMargin F 0

variable {s : ℝ} {F : ℂ → ℂ}

/-- Strict convexity is a conclusion for the actual filled polar mask. -/
theorem generic_admissible_body (hs : 0 < s)
    (hp : ∀ z : ℂ, |z.im| < s → F (z + 2*π) = F z)
    (hf : DifferentiableOn ℂ F {z : ℂ | |z.im| < s})
    (hc : GenericPolarMargin F 0) :
    IsCompact (radialBody F) ∧ StrictConvex ℝ (radialBody F) ∧
      (0 : ℂ) ∈ interior (radialBody F) ∧
      HasRadialMask (radialBody F) (fun t => (F t).re) ∧
      range (polarPoint F) = frontier (radialBody F) := by
  let r := fun t : ℝ => (F t).re
  let f : ℂ → ℂ := fun z => ↑(r z.re)
  have hr : Function.Periodic r (2*π) := generic_trace_periodic hs hp
  have hfp : Function.Periodic f (2 * (π : ℂ)) := by
    intro z
    unfold f
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.add_re, Complex.ofReal_re, hr z.re]
  obtain ⟨hd,hd',_⟩ := generic_trace_smooth hs hf
  have hrc : Continuous r := hd.continuous
  obtain ⟨m,⟨t,rfl⟩,hm⟩ := (hr.compact_of_continuous two_pi_pos.ne' hrc).exists_isMinOn
    (range_nonempty _) continuous_id.continuousOn
  have hmin : ∀ u : ℝ, r t ≤ (f u).re := fun u => hm (mem_range_self u)
  have ht := (hc t).1
  obtain ⟨hconv,hstrict⟩ := convex_of_polar_curvature hfp hd hd' hc
  have hfront := range_polarPoint hfp hrc ht hmin hconv
  obtain ⟨hK,hmask⟩ := generic_compact_radial_realization hrc hr (fun u => (hc u).1)
  rw [← generic_radialBody_trace F]
  exact ⟨hK,hstrict hfront,zero_mem_interior_radialBody ht hmin,hmask,hfront⟩

theorem GenericStripAdmissible.strictConvex (h : GenericStripAdmissible s F) (hs : 0 < s) :
    StrictConvex ℝ (radialBody F) :=
  (generic_admissible_body hs h.periodic h.holomorphic h.polar).2.1

theorem generic_perturbation_continuousOn {S : Set ℂ} (hf : ContinuousOn F S)
    (k : ℕ) (a : ℝ) : ContinuousOn (genericPerturbation F k a) S := by
  have h : Continuous (fun z : ℂ => (a:ℂ) * Complex.cos (k * z)) :=
    continuous_const.mul (Complex.continuous_cos.comp (continuous_const.mul continuous_id))
  exact hf.add h.continuousOn

/-- Even modes preserve each half-period identity, including on the real axis
or on a strip with continuous boundary values. -/
theorem generic_perturbation_half_period {k : ℕ} (hk : Even k) (a : ℝ)
    (z : ℂ) (hz : F (z + π) = F z) :
    genericPerturbation F k a (z + π) = genericPerturbation F k a z := by
  obtain ⟨j,rfl⟩ := hk
  rw [genericPerturbation, genericPerturbation, hz, mul_add,
    show ((↑(j+j) : ℂ) * (π : ℂ)) = (j:ℂ) * (2*π) by push_cast; ring,
    Complex.cos_add_nat_mul_two_pi]

/-- A half-period on the real axis gives central symmetry of the filled body. -/
theorem generic_radialBody_symmetric (hp : ∀ t : ℝ, F (t + (π:ℂ)) = F t) :
    ∀ z ∈ radialBody F, -z ∈ radialBody F := by
  rintro _ ⟨t,u,hu,rfl⟩
  refine ⟨t+π,u,hu,?_⟩
  have he : circleMap 0 1 (t+π) = -circleMap 0 1 t := by
    apply Complex.ext <;> simp [circleMap_zero_re,circleMap_zero_im]
  rw [polarPoint,polarPoint,Complex.ofReal_add,hp t,he,mul_neg,mul_neg]

theorem GenericStripAdmissible.perturbation (h : GenericStripAdmissible s F)
    {k : ℕ} {a ε : ℝ} (hc : GenericPolarMargin (genericPerturbation F k a) 0)
    (he : ∀ z : ℂ, |z.im| < s → ‖genericPerturbation F k a z - F z‖ ≤ ε) :
    GenericStripAdmissible s (genericPerturbation F k a) := by
  refine ⟨?_,generic_perturbation_periodic h.periodic k a,
    generic_perturbation_holomorphic h.holomorphic k a,?_,hc⟩
  · obtain ⟨M,hM⟩ := h.bounded
    exact ⟨ε+M,fun z hz => (norm_le_norm_sub_add _ (F z)).trans
      (add_le_add (he z hz) (hM z hz))⟩
  · intro t
    rw [generic_perturbation_real,Complex.add_im,Complex.ofReal_im,h.real_on_real,add_zero]

/-- Both prescribed signs, and all intermediate amplitudes, eventually stay
in V_s with one positive lower bound independent of k, a and the angle. -/
theorem GenericStripAdmissible.eventual_perturbations (h : GenericStripAdmissible s F)
    (hs : 0 < s) (hs' : s ≤ log 2 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, ∀ a : ℝ, |a| ≤ genericAmplitude k →
      GenericPolarMargin (genericPerturbation F k a) c ∧
      GenericStripAdmissible s (genericPerturbation F k a) := by
  obtain ⟨c,hc,hk⟩ := generic_eventual_polar_margin hs h.periodic h.holomorphic h.polar
  refine ⟨c,hc,?_⟩
  filter_upwards [hk,generic_eventual_signed_close F zero_lt_one] with k hm he a ha
  refine ⟨hm a ha,h.perturbation ((hm a ha).mono hc.le) (ε:=1) ?_⟩
  exact fun z hz => (he a ha z (hz.le.trans hs')).le

/-- One admissible sign has a normalized wave violating the physical bound
at the prescribed dilation for every sufficiently large integer frequency. -/
theorem GenericStripAdmissible.eventual_witness (h : GenericStripAdmissible s F)
    (hs : 0 < s) (hs' : s ≤ log 2 / 2) :
    ∃ m c : ℝ, 0 < m ∧ IsLeast (range fun t : ℝ => (F t).re) m ∧ 0 < c ∧
      ∀ N ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
        N < √((k:ℝ)/m^2) ∧
        ∃ a : ℝ, (a = -genericAmplitude k ∨ a = genericAmplitude k) ∧
          let G := genericPerturbation F k a
          (∀ z : ℂ, |z.im| ≤ log 2 / 2 → ‖G z - F z‖ < ε) ∧
          GenericPolarMargin G c ∧ GenericStripAdmissible s G ∧
          StrictConvex ℝ (radialBody G) ∧ GenericPhysicalWitness G √((k:ℝ)/m^2) := by
  obtain ⟨m,hm,hmin,hw⟩ := generic_eventual_physical_witness hs h.periodic h.holomorphic
    h.real_on_real (fun t => (h.polar t).1)
  obtain ⟨c,hc,hk⟩ := h.eventual_perturbations hs hs'
  refine ⟨m,c,hm,hmin,hc,?_⟩
  intro N ε hε
  filter_upwards [hw N ε hε,hk] with k hwk hpk
  obtain ⟨hN,a,ha,he,hphys⟩ := hwk
  obtain ⟨hmargin,hG⟩ := hpk a (generic_signed_amplitude_le ha)
  exact ⟨hN,a,ha,he,hmargin,hG,hG.strictConvex hs,hphys⟩

/-- The approximation step for density, with a uniform error ε/2. The same G
preserves every half-period identity and every set of continuity of F, so the
construction also applies to the symmetric and closed-strip subspaces. -/
theorem GenericStripAdmissible.nearby_violation (h : GenericStripAdmissible s F)
    (hs : 0 < s) (hs' : s ≤ log 2 / 2) (N : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (G : ℂ → ℂ) (R : ℝ), GenericStripAdmissible s G ∧ N < R ∧
      (∀ z : ℂ, |z.im| ≤ s → ‖G z - F z‖ ≤ ε / 2) ∧
      (∀ z : ℂ, F (z + π) = F z → G (z + π) = G z) ∧
      (∀ S : Set ℂ, ContinuousOn F S → ContinuousOn G S) ∧
      StrictConvex ℝ (radialBody G) ∧ GenericPhysicalWitness G R := by
  obtain ⟨m,_,_,_,_,hw⟩ := h.eventual_witness hs hs'
  obtain ⟨j,hj⟩ := eventually_atTop.1 (hw N _ (half_pos hε))
  obtain ⟨hN,a,_,he,_,hG,hstrict,hphys⟩ := hj (j+j) (Nat.le_add_right _ _)
  refine ⟨genericPerturbation F (j+j) a,√(((j+j:ℕ):ℝ)/m^2),hG,hN,?_,?_,?_,hstrict,hphys⟩
  · exact fun z hz => (he z (hz.trans hs')).le
  · exact generic_perturbation_half_period ⟨j,rfl⟩ a
  · exact fun _ hcont => generic_perturbation_continuousOn hcont _ _

#print axioms generic_admissible_body
#print axioms generic_perturbation_continuousOn
#print axioms generic_perturbation_half_period
#print axioms generic_radialBody_symmetric
#print axioms GenericStripAdmissible.eventual_perturbations
#print axioms GenericStripAdmissible.eventual_witness
#print axioms GenericStripAdmissible.nearby_violation

end Wigner.Oval
