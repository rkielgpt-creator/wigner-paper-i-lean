module
public import CarrierInverse
public import CarrierAmplification

@[expose] public section

/-! # Quantitative block amplification, Paper I, Lemma 3.6 -/
noncomputable section
namespace Wigner.NegativeCorrection
open Matrix Filter Real Flandrin
open scoped Topology ComplexConjugate

theorem negative_carrier_blocks {α : Type*} {l : Filter α} {τ : α → ℝ} {k : ℕ}
    {K : α → Fin (k+1) ⊕ Fin (k+1) → Fin (k+1) ⊕ Fin (k+1) → ℂ}
    {D : Fin (k+1) ⊕ Fin (k+1) → Fin (k+1) ⊕ Fin (k+1) → ℝ}
    {b η : ℝ} (hη : 0 < η) (hsmall : (2*(k:ℝ)+3)*η < b)
    (hτ : Tendsto τ l atTop)
    (hsym : ∀ i j, ∀ᶠ t in l, K t (.inr j) (.inl i) = conj (K t (.inl i) (.inr j)))
    (hne : ∀ i j, ∀ᶠ t in l, K t (.inl i) (.inr j) ≠ 0)
    (hr : ∀ i j, Tendsto (fun t => (τ t)⁻¹ * Real.log ‖K t i j‖) l (𝓝 (D i j)))
    (hl : ∀ i j, D (.inl i) (.inl j) < η)
    (hR : ∀ i j, D (.inr i) (.inr j) < η)
    (hD : ∀ i j, b - η < D (.inl i) (.inr j) ∧ D (.inl i) (.inr j) < b + η)
    (ρ : Equiv.Perm (Fin (k+1)))
    (hρ : ∀ σ : Equiv.Perm (Fin (k+1)), σ ≠ ρ →
       ∑ i, D (.inl i) (.inr (σ i)) < ∑ i, D (.inl i) (.inr (ρ i))) :
    ∀ᶠ t in l, ¬ AtMostNegSquares k (K t) := by
  let C (t : α) := Matrix.of fun i j => K t (.inl i) (.inr j)
  let d (i j : Fin (k+1)) := D (.inl i) (.inr j)
  have hC : ∀ᶠ t in l, ∀ i j, C t i j ≠ 0 :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => hne i j
  have hc (i j) : Tendsto (fun t => (τ t)⁻¹ * log ‖C t i j‖) l (𝓝 (d i j)) :=
    hr (.inl i) (.inr j)
  have hdet := eventually_carrier_det_ne_zero hτ hC hc ρ hρ
  have hrate := tendsto_carrier_det_rate hτ hC hc ρ hρ
  have ht : ∀ᶠ t in l, ∀ i j, ‖C t i j‖ ≤ exp ((b+η)*τ t) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_carrier_norm_le hτ (hc i j) (hD i j).2
  have hlow : ((k:ℝ)+1)*(b-η) ≤ ∑ i, d i (ρ i) := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one] using (Finset.sum_le_sum (s := Finset.univ)
        (fun i _ => (show b - η < d i (ρ i) from (hD i (ρ i)).1).le))
  have gap : (k:ℝ)*(b+η) + 2*η < ∑ i, d i (ρ i) := by
    apply lt_of_lt_of_le _ hlow
    linarith
  have hi := eventually_carrier_inverse hτ hrate hdet ht gap
  have hA : ∀ᶠ t in l, ∀ i j, ‖K t (.inl i) (.inl j)‖ ≤ exp (η*τ t) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_carrier_norm_le hτ (hr _ _) (hl i j)
  have hB : ∀ᶠ t in l, ∀ i j, ‖K t (.inr i) (.inr j)‖ ≤ exp (η*τ t) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_carrier_norm_le hτ (hr _ _) (hR i j)
  have hs : ∀ᶠ t in l, ∀ i j, K t (.inr j) (.inl i) = conj (K t (.inl i) (.inr j)) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => hsym i j
  filter_upwards [hs, hdet, hA, hB, hi, carrier_exp_domination (((k+1:ℕ):ℝ)^2)
    hτ (show η < 2*η by linarith)] with t hs' hdet' hA' hB' hi' hdom
  exact not_atMostNegSquares_of_inverse (C := C t) (fun _ _ => rfl) hs' hdet'
    hA' hB' (exp_pos _) hdom hi'

#print axioms negative_carrier_blocks
end Wigner.NegativeCorrection
