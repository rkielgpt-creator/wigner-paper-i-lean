module
public import WignerSupplementGeneralGeometryTransferDot
public import ShearVacuumCancel
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

/-! The literal smooth dyadic profiles in Supplement Lemmas 5.1 and 5.2,
and the precise scalar estimate still required from the general analytic
singular-Radon theorem. All estimates are propositions, not axioms.
A profile can depend on the entire pair of scale indices; no recurrence,
Cauchy shape, fixed shear, rectangular mask or derivative-order reduction
is imposed on the scalar theorem. -/
noncomputable section
namespace Wigner.SupplementPV
open MeasureTheory Set Flandrin.Graph
open scoped ContDiff ENNReal

structure PaperDyadicBumpDot (J : ℕ → ℝ) (ψ : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  annulus : ∀ t : ℝ, ¬ ((1:ℝ)/2 ≤ |t| ∧ |t| ≤ 2) → ψ t = 0
  cancel : (∫ t, ψ t) = 0
  jets : ∀ n : ℕ, ∀ t : ℝ, ‖iteratedDeriv n ψ t‖ ≤ J n

def paperDyadicBudgetDot (J : ℕ → ℝ) : ℝ :=
  max 0 (max (J 0) (max (J 1) (J 2)))

theorem paperDyadicBudget_nonneg_dot (J : ℕ → ℝ) :
    0 ≤ paperDyadicBudgetDot J := le_max_left _ _

theorem PaperDyadicBumpDot.window {J : ℕ → ℝ} {ψ : ℝ → ℂ}
    (h : PaperDyadicBumpDot J ψ) : ∀ t ∉ Icc (-2:ℝ) 2, ψ t = 0 := by
  intro t ht
  apply h.annulus t
  intro h'
  exact ht (abs_le.mp h'.2)

theorem PaperDyadicBumpDot.localBump {J : ℕ → ℝ} {ψ : ℝ → ℂ}
    (h : PaperDyadicBumpDot J ψ) : LocalBump ψ (paperDyadicBudgetDot J) := by
  refine ⟨h.window,?_,deriv ψ,fun t => (h.smooth.differentiable (by simp) t).hasDerivAt,
    h.smooth.continuous_deriv (by simp),?_⟩
  · intro t
    exact (by simpa only [iteratedDeriv_zero] using h.jets 0 t : ‖ψ t‖ ≤ J 0).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · intro t
    exact (by simpa only [iteratedDeriv_one] using h.jets 1 t :
      ‖deriv ψ t‖ ≤ J 1).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

theorem PaperDyadicBumpDot.cancellingBump {J : ℕ → ℝ} {ψ : ℝ → ℂ}
    (h : PaperDyadicBumpDot J ψ) : CancellingBump ψ (paperDyadicBudgetDot J) := by
  refine ⟨h.smooth,h.window,h.localBump.bound,?_,h.cancel⟩
  intro t
  exact (by simpa only [show 2 = (1:ℕ)+1 from rfl,iteratedDeriv_succ,iteratedDeriv_zero]
    using h.jets 2 t : ‖deriv (deriv ψ) t‖ ≤ J 2).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

theorem paperDyadicBump_zero_dot (J : ℕ → ℝ) (hJ : ∀ n, 0 ≤ J n) :
    PaperDyadicBumpDot J (fun _ => 0) := by
  refine ⟨contDiff_const,fun _ _ => rfl,by simp,?_⟩
  intro n t
  simpa [iteratedDeriv_const] using hJ n

/-- The two families need not have identical budgets: replacing the
two budgets by their pointwise maximum is harmless. -/
theorem PaperDyadicBumpDot.mono {J K : ℕ → ℝ} {ψ : ℝ → ℂ}
    (h : PaperDyadicBumpDot J ψ) (hJK : ∀ n, J n ≤ K n) :
    PaperDyadicBumpDot K ψ :=
  ⟨h.smooth,h.annulus,h.cancel,fun n t => (h.jets n t).trans (hJK n)⟩

/-- A finite selection of *ordered* scale pairs. In the second
coordinate the actual scale is r 2^(-i-l), not r 2^(-l).
The Haar/window part is independent of all profile seminorms.
For the full analytic Lie-group theorem this statement is needed
for the product curve and for its coordinate reversal. -/
def GeneralOrderedProductScalarInputDot {G : Type*} [MeasurableSpace G] [Mul G]
    (μ : Measure G) (S T : Set G) (g : ℝ × ℝ → G) : Prop :=
  ∃ r₀ : ℝ, 0 < r₀ ∧
    (∀ h ∈ S, ∀ z : ℝ × ℝ, |z.1| ≤ 2*r₀ → |z.2| ≤ 2*r₀ → h*g z ∈ T) ∧
    ∀ J : ℕ → ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ),
      (∀ p ∈ s, PaperDyadicBumpDot J (ψ p)) →
      (∀ p ∈ s, PaperDyadicBumpDot J (χ p)) →
      ∀ a b : ℝ, ScalarMaskEstimate μ S T g s ψ χ a b r C

/-- Literal normalized one-variable dyadic kernel in the original
coordinate, with an arbitrary finite selected set of scales. -/
def generalLineProfileDot (r : ℝ) (s : Finset ℕ) (ψ : ℕ → ℝ → ℂ)
    (a : ℝ) (A : ℝ → ℂ) (t : ℝ) : ℂ :=
  A t * (∑ i ∈ s, (scale r i : ℂ)⁻¹ * ψ i (t / scale r i)) *
    shiftCharacterDot a t

/-- Exactly the additional general one-parameter scalar statement
needed for arbitrary compact analytic parameter families. The
parameter type and its compact parameter set are arbitrary. The
amplitude, modulation, omitted scale indices and Haar windows are
all literal. Analyticity and compactness are hypotheses of the
as-yet unproved theorem which would provide this proposition. -/
def GeneralLineScalarInputDot {G X : Type*} [MeasurableSpace G] [Mul G]
    (μ : Measure G) (S T : Set G) (K : Set X)
    (g : X → ℝ → G) (A : X → ℝ → ℂ) : Prop :=
  ∃ r₀ : ℝ, 0 < r₀ ∧
    (∀ u ∈ K, ∀ h ∈ S, ∀ t : ℝ, |t| ≤ 2*r₀ → h*g u t ∈ T) ∧
    ∀ J : ℕ → ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ u ∈ K, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ (s : Finset ℕ) (ψ : ℕ → ℝ → ℂ),
      (∀ i ∈ s, PaperDyadicBumpDot J (ψ i)) → ∀ a : ℝ,
      ∀ f : G → ℂ, Measurable f → Function.support f ⊆ T →
      localL2MassDot (μ.restrict T) f ≠ (⊤ : ENNReal) →
      localL2MassDot (μ.restrict S) (localScalarTranslationDot volume
        (g u) (generalLineProfileDot r s ψ a (A u)) f) ≤
        ENNReal.ofReal (C^2) * localL2MassDot (μ.restrict T) f

end Wigner.SupplementPV

namespace Flandrin.Graph
open Wigner.SupplementPV Matrix MeasureTheory
open scoped Topology ENNReal Matrix.Norms.Operator

/-- This is the exact *general* two-variable scalar input to the
quadratic metaplectic argument, distinct from SpProfileInput
(which tests only the specific regularized Cauchy profiles).
It is not at present a checked consequence of the specialized
nonzero-shear Stein–Street proof. -/
def GeneralSpScalarInputDot {d : ℕ} (P Q : Mat d) : Prop :=
  ∃ ρ r₀ : ℝ, 0 < ρ ∧ 0 < r₀ ∧
    ∀ J : ℕ → ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ),
      (∀ p ∈ s, PaperDyadicBumpDot J (ψ p)) →
      (∀ p ∈ s, PaperDyadicBumpDot J (χ p)) →
      ∀ a b : ℝ, SpScalarMask P Q ρ s ψ χ a b r C

theorem general_ordered_input_band_dot {d : ℕ} {P Q : Mat d}
    (hd : 0 < d) (hp : P.PosDef) (hq : Q.IsSymm)
    (hscalar : GeneralSpScalarInputDot P Q) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ J : ℕ → ℝ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ (r N : ℝ) (v : PhysicalH d), 0 < r → r ≤ r₀ → 0 < N →
      ‖v‖ ≤ 1 → Band N v →
      ∀ (a b : ℝ) (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ),
      (∀ p ∈ s, PaperDyadicBumpDot J (ψ p)) →
      (∀ p ∈ s, PaperDyadicBumpDot J (χ p)) →
      ‖∑ p ∈ s, bandPiece (physicalPair P Q) v ψ χ a b r p‖ ≤ B := by
  obtain ⟨ρ,u,hρ,hu,h⟩ := hscalar
  obtain ⟨v,hv,hTransfer⟩ := general_sp_transfer_geometry_first_dot hd hp hq hρ
  refine ⟨min u v,lt_min hu hv,?_⟩
  intro J
  obtain ⟨L,hL,hS⟩ := h J
  obtain ⟨B,hB,hB'⟩ := hTransfer (paperDyadicBudgetDot J) L
    (paperDyadicBudget_nonneg_dot J) hL
  refine ⟨B,hB,?_⟩
  intro r N w hr hrv hN hw hband a b s ψ χ hψ hχ
  exact hB' r N w hr (hrv.trans (min_le_right _ _)) hN hw hband a b s ψ χ
    (fun p hp => (hψ p hp).localBump) (fun p hp => (hχ p hp).localBump)
    (fun t ht => hS r hr (hrv.trans (min_le_left _ _)) t ψ χ
      (fun p hp => hψ p (ht hp)) (fun p hp => hχ p (ht hp)) a b)

#print axioms Wigner.SupplementPV.PaperDyadicBumpDot.localBump
#print axioms Wigner.SupplementPV.PaperDyadicBumpDot.cancellingBump
#print axioms Wigner.SupplementPV.paperDyadicBump_zero_dot
#print axioms general_ordered_input_band_dot
end Flandrin.Graph
