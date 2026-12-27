module
public import StripTopology
public import ChordBody

@[expose] public section

/-! The relative supremum topology, openness and the category conclusion.
The optional conditions are imposed by setting either parameter to True.
The Baire property of the profile space is used only for density of the
infinite intersection. -/
noncomputable section
namespace Wigner.Oval
open Set Real Filter Topology MeasureTheory Wigner.Fock Wigner.Strip.Chord
open scoped Pointwise

structure StripProfile (s : ℝ) (symm boundary : Prop) where
  F : ℂ → ℂ
  bounded : ∃ M : ℝ, ∀ z : ℂ, |z.im| < s → ‖F z‖ ≤ M
  periodic : ∀ z : ℂ, |z.im| < s → F (z + 2*π) = F z
  holomorphic : DifferentiableOn ℂ F {z : ℂ | |z.im| < s}
  real_on_real : ∀ t : ℝ, (F t).im = 0
  polar : let r := fun t : ℝ => (F t).re
          ∀ t : ℝ, 0 < r t ∧ 0 < r t ^ 2 + 2 * deriv r t ^ 2 - r t * deriv (deriv r) t
  half : symm → ∀ t : ℝ, F (t + (π:ℂ)) = F t
  extend : boundary → ContinuousOn F {z : ℂ | |z.im| ≤ s}

namespace StripProfile
variable {s : ℝ} {symm boundary : Prop}

def restriction (P : StripProfile s symm boundary) :
    BoundedContinuousFunction {z : ℂ // |z.im| < s} ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z => P.F z)
    P.holomorphic.continuousOn.domRestrict P.bounded.choose
    (fun z => P.bounded.choose_spec z z.property)

/-- Representatives differing only off the strip have distance zero. -/
instance : PseudoMetricSpace (StripProfile s symm boundary) :=
  PseudoMetricSpace.induced restriction inferInstance

def mass (P : StripProfile s symm boundary) (R : ℝ) (f : WaveSpace) : ℝ :=
  (∫ z in R • radialBody P.F, wignerLp 1 f f z).re

def PolarFormula (s : ℝ) (symm boundary : Prop) : Prop :=
  ∀ (P : StripProfile s symm boundary) (R : ℝ), 0 < R → ∀ f : WaveSpace,
    (∫ t in -π..π, ∫ u in 0..R * (P.F t).re,
        (u : ℂ) * wignerLp 1 f f (circleMap 0 u t)).re = mass P R f

def Approximation (s : ℝ) (symm boundary : Prop) : Prop :=
  ∀ (P : StripProfile s symm boundary) (N ε : ℝ), 0 < ε →
    ∃ Q : StripProfile s symm boundary,
      (∀ z : ℂ, |z.im| < s → ‖Q.F z - P.F z‖ ≤ ε / 2) ∧
      ∃ R, N < R ∧ ∃ f, ‖f‖ = 1 ∧ 1 < mass Q R f

theorem continuous_mass (hi : PolarFormula s symm boundary) (hs : 0 < s) (R : ℝ) (hR : 0 < R) (f : WaveSpace) :
    Continuous (fun P : StripProfile s symm boundary => mass P R f) := by
  let r := fun (P : StripProfile s symm boundary) (t : ℝ) => (P.F t).re
  have hc : Continuous (restriction (s := s) (symm := symm) (boundary := boundary)) :=
    continuous_induced_dom
  let e : ℝ → {z : ℂ // |z.im| < s} := fun t => ⟨t, by simpa using hs⟩
  have he : Continuous e := Complex.continuous_ofReal.subtype_mk _
  have hr : Continuous (fun p : StripProfile s symm boundary × ℝ => r p.1 p.2) :=
    Complex.continuous_re.comp ((hc.comp continuous_fst).eval (he.comp continuous_snd))
  apply (strip_radial_continuous r hr R f).congr
  exact fun P => hi P R hR f

theorem dense_step (ha : Approximation s symm boundary) (N : ℝ)
    (P : StripProfile s symm boundary) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : StripProfile s symm boundary, dist Q P < ε ∧
      ∃ R, N < R ∧ ∃ f, ‖f‖ = 1 ∧ 1 < mass Q R f := by
  obtain ⟨Q,he,hQ⟩ := ha P N ε hε
  refine ⟨Q,?_,hQ⟩
  change dist Q.restriction P.restriction < ε
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply (BoundedContinuousFunction.dist_le (half_pos hε).le).mpr
  intro z
  rw [dist_eq_norm]
  exact he z z.property

/-- Given the polar identity and approximation theorem, only density
of arbitrarily late violations uses the Baire property of the admissible class. -/
theorem generic_of_approximation (hs : 0 < s) (hi : PolarFormula s symm boundary)
    (ha : Approximation s symm boundary) :
    let late := {P : StripProfile s symm boundary | ∀ N : ℝ, ∃ R, N < R ∧ 0 < R ∧
      ∃ f, ‖f‖ = 1 ∧ 1 < mass P R f}
    let sharp := {P : StripProfile s symm boundary | ∀ R, 0 < R →
      ∀ f, ‖f‖ = 1 → mass P R f ≤ 1}
    IsGδ late ∧ late ∈ residual (StripProfile s symm boundary) ∧
      (BaireSpace (StripProfile s symm boundary) → Dense late) ∧
      IsClosed sharp ∧ IsNowhereDense sharp :=
  strip_scales mass (continuous_mass hi hs) (dense_step ha)

#print axioms continuous_mass
#print axioms dense_step
#print axioms generic_of_approximation
end StripProfile
end Wigner.Oval
