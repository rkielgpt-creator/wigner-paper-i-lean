module
public import FixedCountSymbol

@[expose] public section

/-! Subcollections of cuts, including the empty family. Only the list
of constraints changes. The physical space and both inputs are fixed. -/

noncomputable section
namespace Flandrin.FixedCount.FlatData
open Complex MeasureTheory Oscillator

variable {α β ι : Type*} [Fintype α] [Fintype β] {d n : ℕ}
    (D : FlatData ι n) (a : Fin d → ι → ℝ) (θ ε M : ι → ℝ)

def restrictCuts (S : Finset ι) : FlatData (↥S) n where
  B i := D.B i.val
  b i := D.b i.val
  v i := D.v i.val
  c i := D.c i.val
  sym i := D.sym i.val
  psd i := D.psd i.val
  compat i j := D.compat i.val j.val

theorem packet_subset_bound
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ S : Finset ι, ScalarEstimate (↥S) (Fin d) B)
    (ha : ∀ j i, 0 ≤ a j i) (he : ∀ i, 0 < ε i) (hM : ∀ i, ε i < M i)
    (z : α → Fin d → ℂ) (w : β → Fin d → ℂ) (f : α → FlatSpace n) (g : β → FlatSpace n)
    (hw : ∀ i j, Integrable (fun y : Pair n => wignerN (f i) (g j) y.1 y.2) volume)
    (S : Finset ι) :
    ‖∫ x, (∏ i ∈ S, truncatedFactor (ε i) (M i) (θ i + D.normalPolynomial a i x)) *
      wignerPhase (packetBlocks z f) (packetBlocks w g) x ∂phaseVolume (d+n)‖ ≤
      B * ‖packetBlocks z f‖ * ‖packetBlocks w g‖ := by
  simp_rw [← Finset.prod_coe_sort S]
  exact (D.restrictCuts S).packet_symbol_bound (fun j i => a j i.val)
    (fun i => θ i.val) (fun i => ε i.val) (fun i => M i.val) hB (h S)
    (fun j i => ha j i.val) (fun i => he i.val) (fun i => hM i.val) z w f g hw

#print axioms packet_subset_bound
end Flandrin.FixedCount.FlatData
