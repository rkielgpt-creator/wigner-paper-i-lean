module
public import FixedCountSubset

@[expose] public section

/-! Arbitrary finite complex linear combinations of full-dimensional
Gaussian packets give physical tests with absolute cross-Wigner integrals.
All coefficients may be assigned to the flat factors, even when n = 0. -/

noncomputable section
namespace Flandrin.FixedCount
open Complex MeasureTheory Filter Oscillator
open scoped ComplexConjugate ComplexInnerProductSpace

variable {α β : Type*} [Fintype α] [Fintype β] {d n : ℕ}

theorem blockLp_smul (f : PhysicalH d) (g : FlatSpace n) (c : ℂ) :
    blockLp f (c • g) = c • blockLp f g := by
  have h : QuasiMeasurePreserving Prod.snd
      (volume : Measure (Vec d × Vec n)) (volume : Measure (Vec n)) :=
    Measure.quasiMeasurePreserving_snd
  have h' := h.comp (splitVec_volume d n).quasiMeasurePreserving
  apply Lp.ext
  filter_upwards [blockLp_ae f (c • g),blockLp_ae f g,Lp.coeFn_smul c (blockLp f g),
    h'.ae (Lp.coeFn_smul c g)] with x h1 h2 h3 h4
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at h3 h4
  rw [h1,h3,h2,blockWave,blockWave,h4,mul_left_comm]

def oscillatorPart (z : Fin (d+n) → ℂ) : Fin d → ℂ := fun i => z (Fin.castAdd n i)
def flatPart (z : Fin (d+n) → ℂ) : Fin n → ℂ := fun i => z (Fin.natAdd d i)

theorem blockLp_packet (z : Fin (d+n) → ℂ) :
    blockLp (packetLp (oscillatorPart z)) (packetLp (flatPart z)) = packetLp z := by
  have h1 : QuasiMeasurePreserving Prod.fst
      (volume : Measure (Vec d × Vec n)) (volume : Measure (Vec d)) :=
    Measure.quasiMeasurePreserving_fst
  have h2 : QuasiMeasurePreserving Prod.snd
      (volume : Measure (Vec d × Vec n)) (volume : Measure (Vec n)) :=
    Measure.quasiMeasurePreserving_snd
  have h := (splitVec_volume d n).quasiMeasurePreserving
  apply Lp.ext
  filter_upwards [blockLp_ae (packetLp (oscillatorPart z)) (packetLp (flatPart z)),
    packetLp_ae z, (h1.comp h).ae (packetLp_ae (oscillatorPart z)),
    (h2.comp h).ae (packetLp_ae (flatPart z))] with x h0 hz hx hy
  simp only [Function.comp_apply] at hx hy
  rw [h0,hz,blockWave,hx,hy]
  unfold packetVec packetTensor
  rw [Fin.prod_univ_add]
  rfl

theorem scaled_packet_integrable (u v : Fin n → ℂ) (c e : ℂ) :
    Integrable (fun y : Pair n =>
      wignerN (c • packetLp u : FlatSpace n) (e • packetLp v : FlatSpace n) y.1 y.2) volume := by
  have mp : MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n))
      (phaseVolume n) (volume : Measure (Pair n)) :=
    volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
  apply (mp.integrable_comp_emb
    (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)).measurableEmbedding).mp
  refine ((wigner_packet_integrable u v).const_mul (c * conj e)).congr ?_
  filter_upwards with x
  change _ = wignerPhase (c • packetLp u) (e • packetLp v) x
  have he (F G : PhysicalH n) : wignerPhase F G x = ((Real.pi:ℂ)⁻¹)^n *
      ⟪phaseReflect (qCoord x) (pCoord x) G,F⟫ :=
    wigner_hilbert _ _ _ _ EventuallyEq.rfl EventuallyEq.rfl _ _
  rw [he,he,map_smul,inner_smul_left,inner_smul_right]
  ring

theorem gaussian_sum_eq (c : α → ℂ) (z : α → Fin (d+n) → ℂ) :
    (∑ i, c i • packetLp (z i)) = packetBlocks
      (fun i => oscillatorPart (z i)) (fun i => c i • packetLp (flatPart (z i))) := by
  simp only [packetBlocks,blockLp_smul,blockLp_packet]

variable (c : α → ℂ) (e : β → ℂ) (z : α → Fin (d+n) → ℂ) (w : β → Fin (d+n) → ℂ)

theorem gaussian_sum_integrable :
    Integrable (wignerPhase (∑ i, c i • packetLp (z i)) (∑ j, e j • packetLp (w j)))
      (phaseVolume (d+n)) := by
  rw [gaussian_sum_eq c z, gaussian_sum_eq e w]
  exact packetBlocks_integrable _ _ _ _ fun _ _ => scaled_packet_integrable _ _ _ _

namespace FlatData
variable {ι : Type*} (D : FlatData ι n) (a : Fin d → ι → ℝ) (θ ε M : ι → ℝ)

/-- The physical truncation bound on arbitrary finite Gaussian sums,
conditional solely on the scalar bound and parameter inequalities. -/
theorem gaussian_symbol_bound [Fintype ι]
    {B : ℝ} (hB : 0 ≤ B) (h : ScalarEstimate ι (Fin d) B)
    (ha : ∀ j i, 0 ≤ a j i) (he : ∀ i, 0 < ε i) (hM : ∀ i, ε i < M i) :
    ‖∫ x, (∏ i, truncatedFactor (ε i) (M i) (θ i + D.normalPolynomial a i x)) *
      wignerPhase (∑ i, c i • packetLp (z i)) (∑ j, e j • packetLp (w j)) x
        ∂phaseVolume (d+n)‖ ≤ B * ‖∑ i, c i • packetLp (z i)‖ * ‖∑ j, e j • packetLp (w j)‖ := by
  rw [gaussian_sum_eq c z, gaussian_sum_eq e w]
  exact D.packet_symbol_bound a θ ε M hB h ha he hM _ _ _ _ fun _ _ =>
    scaled_packet_integrable _ _ _ _

theorem gaussian_subset_bound
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ S : Finset ι, ScalarEstimate (↥S) (Fin d) B)
    (ha : ∀ j i, 0 ≤ a j i) (he : ∀ i, 0 < ε i) (hM : ∀ i, ε i < M i)
    (S : Finset ι) :
    ‖∫ x, (∏ i ∈ S, truncatedFactor (ε i) (M i) (θ i + D.normalPolynomial a i x)) *
      wignerPhase (∑ i, c i • packetLp (z i)) (∑ j, e j • packetLp (w j)) x
        ∂phaseVolume (d+n)‖ ≤ B * ‖∑ i, c i • packetLp (z i)‖ * ‖∑ j, e j • packetLp (w j)‖ := by
  rw [gaussian_sum_eq c z, gaussian_sum_eq e w]
  exact D.packet_subset_bound a θ ε M hB h ha he hM _ _ _ _
    (fun _ _ => scaled_packet_integrable _ _ _ _) S

#print axioms gaussian_symbol_bound
#print axioms gaussian_subset_bound
end FlatData
#print axioms gaussian_sum_eq
#print axioms gaussian_sum_integrable
#print axioms scaled_packet_integrable
end Flandrin.FixedCount

