module
public import CarrierBlocks
public import CarrierNegativeCount

@[expose] public section

/-!
# Amplification on two parameter curves (Paper I, Lemma 3.6)

Only pointwise convergence of the logarithmic rates is needed. Choose
the lists once, before taking the eventual bounds in the filter.
-/
noncomputable section
namespace Wigner.NegativeCorrection
open Filter Set Flandrin
open scoped Topology ComplexConjugate

theorem joint_carrier_samples {N : ℕ}
    {D A B G H : ℝ → ℝ → ℝ} {u v η : ℝ} (hη : 0 < η)
    (hA : ContinuousAt A.uncurry (u,u)) (hB : ContinuousAt B.uncurry (v,v))
    (ha : A u u = 0) (hb : B v v = 0)
    (hDcont : ContinuousAt D.uncurry (u,v))
    (hd : ∀ᶠ p in 𝓝 (u,v), HasDerivAt (fun t => D t p.2) (G p.1 p.2) p.1 ∧
      HasDerivAt (G p.1) (H p.1 p.2) p.2)
    (hc : ∀ᶠ p in 𝓝 (u,v), ContinuousAt H.uncurry p) (hH : H u v ≠ 0) :
    ∃ x y : Fin N → ℝ, (∀ i j, A (x i) (x j) < η) ∧ (∀ i j, B (y i) (y j) < η) ∧
      (∀ i j, D u v - η < D (x i) (y j) ∧ D (x i) (y j) < D u v + η) ∧
      ∃ ρ : Equiv.Perm (Fin N), ∀ σ : Equiv.Perm (Fin N), σ ≠ ρ →
        ∑ i, D (x i) (y (σ i)) < ∑ i, D (x i) (y (ρ i)) := by
  obtain ⟨r,hr,hs⟩ := exists_carrier_rectangle_sign hd hc hH
  have hnear : ∀ᶠ p in 𝓝 (u,v), D u v - η < D p.1 p.2 ∧ D p.1 p.2 < D u v + η :=
    (hDcont.tendsto.eventually_const_lt (show D u v - η < D u v from sub_lt_self _ hη)).and
      (hDcont.tendsto.eventually_lt_const (show D u v < D u v + η from lt_add_of_pos_right _ hη))
  have hL : ∀ᶠ p in 𝓝 (u,u), A p.1 p.2 < η :=
    hA.tendsto.eventually_lt_const (show A u u < η by rwa [ha])
  have hR : ∀ᶠ p in 𝓝 (v,v), B p.1 p.2 < η :=
    hB.tendsto.eventually_lt_const (show B v v < η by rwa [hb])
  obtain ⟨a,ha',hball⟩ := Metric.eventually_nhds_iff.mp hnear
  obtain ⟨d,hd',hleft⟩ := Metric.eventually_nhds_iff.mp hL
  obtain ⟨e',he',hright⟩ := Metric.eventually_nhds_iff.mp hR
  let δ := min (min r a) (min d e')
  have hδ : 0 < δ := lt_min (lt_min hr ha') (lt_min hd' he')
  have hδr : δ ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have hδa : δ ≤ a := (min_le_left _ _).trans (min_le_right _ _)
  have hδd : δ ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have hδe : δ ≤ e' := (min_le_right _ _).trans (min_le_right _ _)
  let e := δ / ((N : ℝ)+1)
  have he : 0 < e := div_pos hδ (by positivity)
  let shift (i : Fin N) := (i.val : ℝ)*e
  have hshift : StrictMono shift := by
    intro i j hij
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hij) he
  have hsmall (i : Fin N) : 0 ≤ shift i ∧ shift i < δ := by
    refine ⟨mul_nonneg (Nat.cast_nonneg _) he.le, ?_⟩
    have hi : (i.val : ℝ) < (N : ℝ) + 1 := by exact_mod_cast (by omega : i.val < N + 1)
    calc
      shift i < ((N : ℝ)+1)*e := mul_lt_mul_of_pos_right hi he
      _ = δ := by dsimp [e]; field_simp
  let x (i : Fin N) := u + shift i
  let y (i : Fin N) := v + shift i
  have hx : StrictMono x := fun _ _ h => add_lt_add_right (hshift h) _
  have hy : StrictMono y := fun _ _ h => add_lt_add_right (hshift h) _
  have hxI (i) : x i ∈ Ioo (u-r) (u+r) := by
    exact ⟨by dsimp [x]; linarith [(hsmall i).1],
      add_lt_add_right ((hsmall i).2.trans_le hδr) _⟩
  have hyI (i) : y i ∈ Ioo (v-r) (v+r) := by
    exact ⟨by dsimp [y]; linarith [(hsmall i).1],
      add_lt_add_right ((hsmall i).2.trans_le hδr) _⟩
  obtain ⟨ρ,hρ⟩ := exists_strict_assignment (fun i j => D (x i) (y j))
    (carrier_rectangle_lists hs hx hy hxI hyI)
  have hdist (a b : ℝ) (i j : Fin N) :
      dist (a + shift i,b + shift j) (a,b) < δ := by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    simp only [add_sub_cancel_left,abs_of_nonneg (hsmall i).1,abs_of_nonneg (hsmall j).1]
    exact ⟨(hsmall i).2, (hsmall j).2⟩
  exact ⟨x,y,fun i j => hleft (y := (x i,x j)) ((hdist u u i j).trans_le hδd),
    fun i j => hright (y := (y i,y j)) ((hdist v v i j).trans_le hδe),
    fun i j => hball (y := (x i,y j)) ((hdist u v i j).trans_le hδa), ρ,hρ⟩

variable {α X : Type*} {l : Filter α} {τ : α → ℝ} {K : α → X → X → ℂ}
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
theorem exists_negative_carrier (k : ℕ) :
    ∃ pts : Fin (k+1) ⊕ Fin (k+1) → X,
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
  refine ⟨pts, negative_carrier_blocks (K := fun t i j => K t (pts i) (pts j))
    (D := fun i j => D (pts i) (pts j)) hη hsmall hτ ?_ ?_ ?_ hl hR hD ρ hρ⟩
  · exact fun i j => hsym (f (x i)) (g (y j))
  · exact fun i j => hne (f (x i)) (g (y j))
  · exact fun i j => hr (pts i) (pts j)

include hτ hsym hne hr hdiag hb hll hrr hlr hd hc hH in
/-- Lemma 3.6 for every positive sample size N = k+1. No uniformity
in the two kernel variables is needed. -/
theorem carrier_amplification (k : ℕ) :
    ∃ pts : Fin (k+1) ⊕ Fin (k+1) → X, ∀ᶠ t in l,
      ∃ h : (Matrix.of fun i j => K t (pts i) (pts j)).IsHermitian,
        k + 1 ≤ Fintype.card {i // h.eigenvalues i < 0} := by
  obtain ⟨pts,hpts⟩ := exists_negative_carrier (f := f) (g := g) (u := u) (v := v)
    hτ hsym hne hr hdiag hb hll hrr hlr hd hc hH k
  have hs : ∀ᶠ t in l, ∀ i j, K t (pts j) (pts i) = conj (K t (pts i) (pts j)) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => hsym (pts i) (pts j)
  refine ⟨pts, ?_⟩
  filter_upwards [hs,hpts] with t ht hnt
  have h : (Matrix.of fun i j => K t (pts i) (pts j)).IsHermitian := by
    ext i j
    exact (ht j i).symm
  exact ⟨h, lt_count_of_not_atMostNegSquares hnt h⟩

#print axioms exists_negative_carrier
#print axioms carrier_amplification
end Wigner.NegativeCorrection
