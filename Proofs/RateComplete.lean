module
public import WignerRateIntegratedUpper
public import RateSubcritical

@[expose] public section

/-!
Theorem 5.6. The first statement uses all radii in the open strip ball,
without a curvature hypothesis. An explicit upper bound δ below ε on the
pointwise error expresses strict inequality in the supremum norm.
-/
noncomputable section
namespace Wigner.Oval.StripProfile
open Real Set Wigner.Fock Wigner.Strip.Chord

variable {s g : ℝ}

/-- The estimate on the open ε-ball of the full real strip space.
The approximation condition already implies boundedness of the profile. -/
def UniformStripEstimate (s g : ℝ) : Prop :=
  ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ f : ℂ → ℂ,
    (∀ z : ℂ, |z.im| < s → f (z + 2*π) = f z) →
    DifferentiableOn ℂ f {z : ℂ | |z.im| < s} →
    (∀ t : ℝ, (f t).im = 0) →
    (∃ δ : ℝ, δ < ε ∧ ∀ z : ℂ, |z.im| < s → ‖f z - 1‖ ≤ δ) →
    ∃ hk : IsCompact (radialBody f), ∀ R : ℝ, 1 ≤ R →
      localizationExcess (h:=1) zero_lt_one (hk.smul R) ≤ C*exp (-g*R^2)

theorem uniform_strip_estimate_iff (hs : 0 < s) (hc : s ≤ critical) (hg : 0 < g) :
    UniformStripEstimate s g ↔ g < Rate.gamma s := by
  constructor
  · rintro ⟨ε,C,hε,hC,hu⟩
    by_contra! he
    refine sharp_no_uniform_rate hs hc he ⟨ε,C,hε,hC,?_⟩
    intro P _ hP
    have herr (z : ℂ) (hz : |z.im| < s) : ‖P.F z - 1‖ ≤ dist P diskProfile := by
      have hh := BoundedContinuousFunction.dist_coe_le_dist (f := P.restriction)
        (g := (diskProfile (s:=s) (symm:=True) (boundary:=True)).restriction) ⟨z,hz⟩
      change dist (P.F z) 1 ≤ dist P diskProfile at hh
      rwa [dist_eq_norm] at hh
    obtain ⟨_,hK⟩ := hu P.F P.periodic P.holomorphic P.real_on_real ⟨_,hP,herr⟩
    exact hK
  · intro hbelow
    obtain ⟨ε,hε,H⟩ := uniform_rate_dilation_upper hs hc hg hbelow
    refine ⟨ε,1,hε,zero_lt_one,?_⟩
    rintro f hp hf hr ⟨δ,hδε,hδ⟩
    obtain ⟨hk,hK⟩ := H f hp hf hr (fun z hz => (hδ z hz).trans hδε.le)
    exact ⟨hk,fun R hR => by rw [one_mul];exact hK R hR⟩

/-- Equivalent formulation for the admissible profiles of Section 8.
Either or both of the optional symmetry and boundary conditions may be imposed. -/
theorem uniform_rate_iff (symm boundary : Prop) (hs : 0 < s) (hc : s ≤ critical)
    (hg : 0 < g) :
    (∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ P : StripProfile s symm boundary, dist P diskProfile < ε →
      ∀ R : ℝ, 1 ≤ R → P.excess hs R ≤ C*exp (-g*R^2)) ↔ g < Rate.gamma s := by
  refine ⟨?_,uniform_rate_upper symm boundary hs hc hg⟩
  rintro ⟨ε,C,hε,hC,hu⟩
  by_contra! he
  refine sharp_no_uniform_rate hs hc he ⟨ε,C,hε,hC,?_⟩
  intro P _ hP
  let Q : StripProfile s symm boundary :=
    ⟨P.F,P.bounded,P.periodic,P.holomorphic,P.real_on_real,P.polar,
      fun _ => P.half trivial,fun _ => P.extend trivial⟩
  exact hu Q hP

/-- Theorem 5.6, including the crossing, the value at the critical width,
the optimality equivalence and sharpness on the symmetric entire subclass. -/
theorem best_uniform_exponent (hs : 0 < s) (hc : s ≤ critical) :
    (s < critical → ∃! x, x ∈ Ioo 0 (Rate.A s) ∧
      2*Rate.crossCost s x = cost 1 x) ∧
    (s = critical → Rate.gamma s = 1) ∧
    (∀ g : ℝ, 0 < g → (UniformStripEstimate s g ↔ g < Rate.gamma s)) ∧
    (∀ g : ℝ, Rate.gamma s ≤ g →
      ¬ ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ P : StripProfile s True True,
        Differentiable ℂ P.F → dist P diskProfile < ε → ∀ R : ℝ, 1 ≤ R →
        P.excess hs R ≤ C * exp (-g * R^2)) :=
  ⟨Rate.sharp_crossing hs,fun e => by rw [e,Rate.gamma_critical],
    fun _ => uniform_strip_estimate_iff hs hc,fun _ => sharp_no_uniform_rate hs hc⟩

#print axioms uniform_strip_estimate_iff
#print axioms uniform_rate_iff
#print axioms best_uniform_exponent
end Wigner.Oval.StripProfile
