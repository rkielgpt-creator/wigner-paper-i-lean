module
public import CarrierSamples

@[expose] public section

/-! # A distinct list for the amplification lemma

The invertible cross block separates points within each arc. The
positive limiting cross rate separates the two arcs from each other.
-/
noncomputable section
namespace Wigner.NegativeCorrection
open Filter Set Flandrin
open scoped Topology ComplexConjugate

variable {α X : Type*} {l : Filter α} [l.NeBot] {τ : α → ℝ} {K : α → X → X → ℂ}
  {D : X → X → ℝ} {f g : ℝ → X} {G H : ℝ → ℝ → ℝ} {u v : ℝ}
  (hτ : Tendsto τ l atTop)
  (hsym : ∀ x y, ∀ᶠ t in l, K t y x = conj (K t x y))
  (hne : ∀ x y, ∀ᶠ t in l, K t x y ≠ 0)
  (hr : ∀ x y, Tendsto (fun t => (τ t)⁻¹ * Real.log ‖K t x y‖) l (𝓝 (D x y)))
  (hdiag : ∀ x, D x x = 0)
  (hb : 0 < D (f u) (g v))
  (hll : ContinuousAt (fun p : ℝ × ℝ => D (f p.1) (f p.2)) (u,u))
  (hrr : ContinuousAt (fun p : ℝ × ℝ => D (g p.1) (g p.2)) (v,v))
  (hlr : ContinuousAt (fun p : ℝ × ℝ => D (f p.1) (g p.2)) (u,v))
  (hd : ∀ᶠ p in 𝓝 (u,v), HasDerivAt (fun t => D (f t) (g p.2)) (G p.1 p.2) p.1 ∧
    HasDerivAt (G p.1) (H p.1 p.2) p.2)
  (hc : ∀ᶠ p in 𝓝 (u,v), ContinuousAt H.uncurry p)
  (hH : H u v ≠ 0)

include hτ hsym hne hr hdiag hb hll hrr hlr hd hc hH in
theorem exists_negative_carrier_injective (k : ℕ) :
    ∃ pts : Fin (k+1) ⊕ Fin (k+1) → X, Function.Injective pts ∧
      ∀ᶠ t in l, ¬ AtMostNegSquares k (fun i j => K t (pts i) (pts j)) := by
  let b := D (f u) (g v)
  have hp : 0 < 2*(k:ℝ)+3 := by positivity
  obtain ⟨η,hη,he⟩ := exists_between (div_pos hb hp)
  have hsmall : (2*(k:ℝ)+3)*η < b := by
    rw [mul_comm]; exact (lt_div_iff₀ hp).mp he
  obtain ⟨x,y,hl,hR,hD,ρ,hρ⟩ := joint_carrier_samples (N := k+1)
    (D := fun a c => D (f a) (g c)) (A := fun a c => D (f a) (f c))
    (B := fun a c => D (g a) (g c)) (u := u) (v := v)
    hη hll hrr (hdiag _) (hdiag _) hlr hd hc hH
  let pts := Sum.elim (fun i => f (x i)) (fun j => g (y j))
  let C (t : α) := Matrix.of (fun i j => K t (f (x i)) (g (y j)))
  have hC : ∀ᶠ t in l, ∀ i j, C t i j ≠ 0 :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => hne _ _
  have hr' (i j) : Tendsto (fun t => (τ t)⁻¹ * Real.log ‖C t i j‖) l
      (𝓝 (D (f (x i)) (g (y j)))) := hr _ _
  obtain ⟨t,ht⟩ := (eventually_carrier_det_ne_zero hτ hC hr' ρ hρ).exists
  have hsep (i j) : f (x i) ≠ g (y j) := by
    intro h
    have hd' : b - η < D (f (x i)) (g (y j)) := (hD i j).1
    rw [h, hdiag] at hd'
    nlinarith [show 0 ≤ (k:ℝ) * η by positivity]
  have hinj : Function.Injective pts := by
    rintro (i|i) (j|j) hij
    · change f (x i) = f (x j) at hij
      by_cases h : i = j
      · rw [h]
      exfalso
      apply ht
      apply Matrix.det_zero_of_row_eq h
      funext a
      change K t (f (x i)) (g (y a)) = K t (f (x j)) (g (y a))
      rw [hij]
    · exact (hsep i j hij).elim
    · exact (hsep j i hij.symm).elim
    · change g (y i) = g (y j) at hij
      by_cases h : i = j
      · rw [h]
      exfalso
      apply ht
      apply Matrix.det_zero_of_column_eq h
      intro a
      change K t (f (x a)) (g (y i)) = K t (f (x a)) (g (y j))
      rw [hij]
  refine ⟨pts, hinj, negative_carrier_blocks (K := fun t i j => K t (pts i) (pts j))
    (D := fun i j => D (pts i) (pts j)) hη hsmall hτ ?_ ?_ ?_ hl hR hD ρ hρ⟩
  · exact fun i j => hsym (f (x i)) (g (y j))
  · exact fun i j => hne (f (x i)) (g (y j))
  · exact fun i j => hr (pts i) (pts j)

include hτ hsym hne hr hdiag hb hll hrr hlr hd hc hH in
/-- Lemma 3.6 for every positive sample size N = k+1. No uniformity
in the two kernel variables is needed. -/
theorem carrier_amplification_distinct (k : ℕ) :
    ∃ pts : Fin (k+1) ⊕ Fin (k+1) → X, Function.Injective pts ∧ ∀ᶠ t in l,
      ∃ h : (Matrix.of fun i j => K t (pts i) (pts j)).IsHermitian,
        k + 1 ≤ Fintype.card {i // h.eigenvalues i < 0} := by
  obtain ⟨pts,hinj,hpts⟩ := exists_negative_carrier_injective (f := f) (g := g) (u := u) (v := v)
    hτ hsym hne hr hdiag hb hll hrr hlr hd hc hH k
  have hs : ∀ᶠ t in l, ∀ i j, K t (pts j) (pts i) = conj (K t (pts i) (pts j)) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => hsym (pts i) (pts j)
  refine ⟨pts, hinj, ?_⟩
  filter_upwards [hs,hpts] with t ht hnt
  have h : (Matrix.of fun i j => K t (pts i) (pts j)).IsHermitian := by
    ext i j
    exact (ht j i).symm
  exact ⟨h, lt_count_of_not_atMostNegSquares hnt h⟩

#print axioms exists_negative_carrier_injective
#print axioms carrier_amplification_distinct
end Wigner.NegativeCorrection
