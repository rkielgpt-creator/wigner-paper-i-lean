module
public import FixedBoolean
public import FixedCountSubset
public import FixedCountGaussian

@[expose] public section
/-! Arbitrary Boolean combinations on the packet span in simultaneous normal
form. The scalar estimate is assumed for each subset of constraints. -/
noncomputable section
namespace Flandrin.FixedCount
open MeasureTheory Real

namespace Dirichlet

theorem weight_le : ‖weight‖ ≤ 1 := by
  rw [weight,norm_inv,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_ofNat,
    Complex.norm_real,Real.norm_of_nonneg pi_pos.le]
  exact inv_le_one_of_one_le₀ (by linarith [two_le_pi])

theorem term_factor {X ι : Type*} (v : ι → X → ℝ) {ε U : ℝ}
    (he : 0 < ε) (hu : ε < U) (s : Finset ι) (x : X) :
    term v ε U s x = weight^s.card * ∏ i ∈ s, truncatedFactor ε U (v i x) := by
  have e (i : ι) : centered ε U (v i x) = weight * truncatedFactor ε U (v i x) := by
    rw [centered,step_formula he hu.le,add_sub_cancel_left]
    rfl
  simp only [term,e,Finset.prod_mul_distrib,Finset.prod_const]

end Dirichlet
namespace FlatData
open Dirichlet

variable {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι] {d n : ℕ}
    (D : FlatData ι n) (a : Fin d → ι → ℝ) (θ : ι → ℝ)

def normalPattern (φ : (ι → Bool) → Prop) :=
  {x : PhaseX (d+n) | φ (fun i => decide (0 < θ i + D.normalPolynomial a i x))}

theorem packet_boolean_bound
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ S : Finset ι, ScalarEstimate (↥S) (Fin d) B)
    (ha : ∀ j i, 0 ≤ a j i)
    (hn : ∀ᵐ x ∂phaseVolume (d+n), ∀ i, θ i + D.normalPolynomial a i x ≠ 0)
    (φ : (ι → Bool) → Prop)
    (z : α → Fin d → ℂ) (w : β → Fin d → ℂ) (f : α → FlatSpace n) (g : β → FlatSpace n)
    (hw : ∀ i j, Integrable (fun y : Pair n => wignerN (f i) (g j) y.1 y.2) volume) :
    ‖∫ x in D.normalPattern a θ φ, wignerPhase (packetBlocks z f) (packetBlocks w g) x
      ∂phaseVolume (d+n)‖ ≤
      4^Fintype.card ι * B * ‖packetBlocks z f‖ * ‖packetBlocks w g‖ := by
  classical
  let v (i : ι) (x : PhaseX (d+n)) := θ i + D.normalPolynomial a i x
  have hv (i : ι) : Measurable (v i) := measurable_const.add (D.normalPolynomial_measurable a i)
  rw [mul_assoc, mul_assoc]
  apply boolean_integral_bound hv (packetBlocks_integrable z w f g hw) hn (by positivity) φ
  intro ε U he hU s
  simp_rw [term_factor v he hU, mul_assoc]
  rw [integral_const_mul,norm_mul,norm_pow]
  refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) weight_le)).trans ?_
  simpa only [v,mul_assoc] using D.packet_subset_bound a θ (fun _ => ε) (fun _ => U)
    hB h ha (fun _ => he) (fun _ => hU) z w f g hw s

#print axioms packet_boolean_bound
end FlatData
end Flandrin.FixedCount
