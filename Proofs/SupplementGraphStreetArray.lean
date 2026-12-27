module
public import SupplementGraphStreetChange

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV Set InverseCutoff
open scoped Topology Matrix.Norms.Operator ENNReal

variable {d : ℕ}


def arrayMap (s : Finset MaskIndex) (ι : MaskIndex → MaskIndex) (p : MaskPoint s) :=
  streetArgs (ι p.1) p.2

def arrayKernel (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ) (p : MaskPoint s) :=
  ψ p.1 p.2.1 * χ p.1 p.2.2

variable {G : Type*} [Mul G] {σ : ℝ} {s : Finset MaskIndex}

theorem arrayKernel_shrink (hs : 0 < σ) (ψ χ : MaskIndex → ℝ → ℂ) (r : ℝ)
    (p : MaskPoint s) :
    arrayKernel s (shrinkBump σ ∘ ψ) (shrinkBump σ ∘ χ) (streetScale s σ p) =
      (σ⁻¹*σ⁻¹) • maskKernel s ψ χ 0 0 r p := by
  simp only [arrayKernel,streetScale,Prod.map_fst,id_eq,Prod.map_snd,Function.comp_apply,
    shrinkBump,inv_mul_cancel_left₀ hs.ne',maskKernel,maskWeight,shiftCharacterDot,zero_mul,
    ofReal_zero,Complex.exp_zero,mul_one]
  simp only [Complex.real_smul,ofReal_mul]
  ring

theorem street_array_shift (hs : 0 < σ) (n : ℕ) (ψ χ : MaskIndex → ℝ → ℂ)
    (g : ℝ × ℝ → G) (F : G × (ℝ × ℝ) → ℂ) :
    streetShift (maskMeasure s) (g ∘ arrayMap s (shiftedIndex n)) (arrayMap s (shiftedIndex n))
        (arrayKernel s (shrinkBump σ ∘ ψ) (shrinkBump σ ∘ χ)) F =
      streetShift (maskMeasure s) (maskMap s g (σ*(1/2)^n)) (maskMap s id (σ*(1/2)^n))
        (maskKernel s ψ χ 0 0 (σ*(1/2)^n)) F := by
  funext z
  apply smul_right_injective ℂ (show (σ⁻¹ * σ⁻¹) ≠ 0 by positivity)
  unfold streetShift
  dsimp only
  rw [←street_scale_integral s hs,←integral_smul]
  apply integral_congr_ae
  filter_upwards with p
  rw [arrayKernel_shrink hs ψ χ (σ*(1/2)^n),smul_mul_assoc,
    Function.comp_apply,arrayMap,show (streetScale s σ p).1 = p.1 from rfl,street_scale_args]
  rfl

/-- The local unmodulated scalar estimate with dyadic dilations as in
Stein--Street, Definition 3.1. Each index is used at most once and the
bounds are uniform on bounded subsets of the test functions. -/
def StreetArrayBound (e : ℝ) : Prop :=
  ∃ a R ρ : ℝ, 0 < a ∧ 0 < R ∧ 0 < ρ ∧ ∀ M : ℕ → ℝ, ∃ L : ℝ,
    ∀ (s : Finset MaskIndex) (ι : MaskIndex → MaskIndex), Function.Injective ι →
    ∀ ψ χ : MaskIndex → ℝ → ℂ,
    (∀ p ∈ s, StreetBump a M (ψ p)) → (∀ p ∈ s, StreetBump a M (χ p)) →
    StreetEstimate Measure.haar volume (spWindow 1 ρ) (spWindow 1 ρ)
      (closedBall (0:ℝ × ℝ) R) (closedBall 0 (2*R)) (maskMeasure s)
      (modeSurface e ∘ arrayMap s ι) (arrayMap s ι) (arrayKernel s ψ χ) L

theorem StreetArrayBound.mode {e : ℝ} (h : StreetArrayBound e) : ModeStreet e := by
  obtain ⟨a,R,ρ,ha,hR,hρ,hh⟩ := h
  intro M
  obtain ⟨L,hL⟩ := hh (shrinkJet a M)
  refine ⟨ρ,R,a/4,L,hρ,hR,by positivity,?_⟩
  intro r hr hr' s ψ χ hψ hχ
  obtain ⟨n,σ,h₀,h₁,rfl⟩ := rebase_dyadic hr hr'
  have hs : 0 < σ := by linarith
  have he := hL s (shiftedIndex n) (shiftedIndex_injective n)
    (shrinkBump σ ∘ ψ) (shrinkBump σ ∘ χ)
    (fun p hp => (hψ p hp).shrink ha h₀ h₁) (fun p hp => (hχ p hp).shrink ha h₀ h₁)
  intro f hf ht hi
  rw [←street_array_shift hs n ψ χ]
  exact he f hf ht hi

theorem StreetArrayBound.scalar {e : ℝ} (h : StreetArrayBound e) : modeScalarInput e :=
  h.mode.scalar

#print axioms StreetArrayBound.scalar
end Flandrin.Graph
