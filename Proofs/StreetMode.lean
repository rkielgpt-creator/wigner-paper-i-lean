module
public import SupplementGraphStreetProjectionLift

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV Set InverseCutoff
open scoped Topology Matrix.Norms.Operator ENNReal Real

variable {d : ℕ}

open WignerPaperISteinStreet
namespace MatrixStreet

open scoped Flandrin.Graph.MatrixStreet

/-- The precise two-variable scalar input used for the opposing pair.
Only the actual comparison matrix at parameter e occurs. This concerns
finite arrays on one fixed pair of Euclidean windows. -/
def ActualModeEstimate (e : ℝ) : Prop :=
  ∃ a R ρ : ℝ, 0 < a ∧ 0 < R ∧ 0 < ρ ∧ ∀ J : ℕ → ℝ, ∃ L : ℝ,
    ∀ (s : Finset MaskIndex) (ι : MaskIndex → MaskIndex), Function.Injective ι →
    ∀ ψ χ : MaskIndex → ℝ → ℂ,
    (∀ p ∈ s, StreetBump a J (ψ p)) → (∀ p ∈ s, StreetBump a J (χ p)) →
    StreetEstimate Measure.addHaar volume (closedBall (1:M) ρ) (closedBall (1:M) ρ)
      (closedBall (0:ℝ × ℝ) R) (closedBall 0 (2*R)) (maskMeasure s)
      (modeMatrix e ∘ arrayMap s ι) (arrayMap s ι) (arrayKernel s ψ χ) L

theorem LocalStreetEuclidean.actual (h : LocalStreetEuclidean) (e : ℝ) :
    ActualModeEstimate e := h _ (modeMatrix_control e)

set_option maxHeartbeats 600000 in
theorem ActualModeEstimate.scalar {e : ℝ} (h : ActualModeEstimate e) : modeScalarInput e := by
  obtain ⟨J,hJ⟩ := street_normalized
  unfold ActualModeEstimate at h
  obtain ⟨a,R,ρ,ha,hR,hρ,hh⟩ := h
  obtain ⟨L,hL⟩ := hh (shrinkJet a J)
  obtain ⟨v,C,hv,hC,hc⟩ := matrix_mask_lift e (streetCost R L) hρ
  refine ⟨1,min 1 (min (a/4) (min (R/2) v)),C,one_pos,by positivity,hC,?_⟩
  intro N r hN hr hr' n b c s
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hr'
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp h₂
  obtain ⟨h₅,h₆⟩ := le_min_iff.mp h₄
  let ψ := largerProfile N r n
  let χ := smallerProfile N r n
  have hx (p : MaskIndex) : StreetProfile J (ψ p) := hJ N r hN hr h₁ n p.1
  have hy (p : MaskIndex) : StreetProfile J (χ p) := hJ N r hN hr h₁ n (p.1+p.2)
  apply hc r b c _ s ψ χ hr h₆ (fun p _ => (hx p).bump) (fun p _ => (hy p).bump)
  refine StreetMask.modulate (R := R) (L := L) ?_ hr (by linarith : 2*r ≤ R)
    (fun p _ => (hx p).bump) (fun p _ => (hy p).bump) b c
  obtain ⟨m,σ,h₀,h₇,he⟩ := rebase_dyadic hr h₃
  have hs : 0 < σ := by linarith
  have he' := hL s (shiftedIndex m) (shiftedIndex_injective m)
    (shrinkBump σ ∘ ψ) (shrinkBump σ ∘ χ)
    (fun p _ => (hx p).shrink ha h₀ h₇) (fun p _ => (hy p).shrink ha h₀ h₇)
  intro f hf ht hi
  rw [he,←street_array_shift hs m ψ χ]
  exact he' f hf ht hi

theorem ActualModeEstimate.profiles {e : ℝ} (h : ActualModeEstimate e) (d : ℕ) :
    SpProfileInput (shearAxis d e) (shearAxis d (-e)) ∧
    SpProfileInput (shearAxis d (-e)) (shearAxis d e) :=
  h.scalar.both d

#print axioms LocalStreetEuclidean.actual
#print axioms ActualModeEstimate.scalar
#print axioms ActualModeEstimate.profiles
end MatrixStreet
end Flandrin.Graph
