module
public import CarrierPayment
public import CarrierPartsScale
public import SchwartzSubgraph

@[expose] public section

/-!
# Zero-index case of the Gaussian carrier argument

The diagonal estimates are enough when the correction space is zero.
The frequency threshold for each spatial scale is independent of both
the center and the modulation, as required by the first moment argument.
-/
noncomputable section
namespace Wigner.NegativeCorrection
open Filter Real
open scoped SchwartzMap

/-- Transfer the two spectral mass bounds to the off-diagonal pairing
and recover the entire extension by taking the first moment. -/
theorem entire_of_zero_index_packets {f : ℝ → ℝ} (hf : Continuous f)
    (hk : IndexLE (subgraphForm f) 0) {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c)
    (hpair : ∀ {σ : ℝ}, 0 < σ → ∀ M x l : ℝ, ∃ u v : 𝓢(ℝ, ℂ),
      subgraphForm f u u = pairingG f σ 0 x (l+M) ∧
      subgraphForm f v v = pairingG f σ 0 x (l-M) ∧
      subgraphForm f u v = pairingG f σ M x l)
    (hmass : ∀ᶠ a : ℝ in atTop, ∀ᶠ M : ℝ in atTop, ∀ x l : ℝ,
      |x| ≤ 2*a → |l| ≤ M/2 →
      ‖pairingG f (√(a/M)) 0 x (l+M)‖ ≤ A * exp (-c*a*M) ∧
      ‖pairingG f (√(a/M)) 0 x (l-M)‖ ≤ A) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ t : ℝ, F t = (f t : ℂ) := by
  apply entire_of_pairingG_decay hf (c := c/4) (by positivity)
  filter_upwards [hmass, eventually_gt_atTop (0:ℝ)] with a h ha
  filter_upwards [h, eventually_gt_atTop (0:ℝ),
    hk.cross_decay (subgraphForm_hermitian f) hA le_rfl hc ha 0] with M hm hM hb
  intro x l hx hl
  obtain ⟨u,v,hu,hv,huv⟩ := hpair (σ := √(a/M)) (by positivity) M x l
  obtain ⟨h₁,h₂⟩ := hm x l hx hl
  rw [← hu] at h₁
  rw [← hv] at h₂
  rw [← huv]
  exact hb (fun i => Fin.elim0 i) u v (fun i => Fin.elim0 i)
    ((Complex.re_le_norm _).trans h₁) ((Complex.re_le_norm _).trans h₂)
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)

#print axioms entire_of_zero_index_packets
end Wigner.NegativeCorrection
