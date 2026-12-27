module
public import FixedCountBox
public import FixedEulerPhaseAdapterDot

@[expose] public section

/-! # A discrete Euler sublevel estimate

Two separated small values give a small Euler derivative at an interior
point. Pairing successive samples preserves the separation of the surviving
points. This avoids a change from radial to directional derivatives.
-/
noncomputable section
namespace Flandrin.FixedCount.Radial
open WignerPaperIFixedEuler Set

theorem pair_step {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    {a b δ u : ℝ} (hd : 0 < δ) (ha : 1 ≤ a) (hb : b ≤ 2) (hs : a + δ ≤ b)
    (h₁ : |f a| ≤ u) (h₂ : |f b| ≤ u) :
    ∃ y ∈ Ioo a b, |E f y| ≤ u * (4/δ) := by
  obtain ⟨y,hy,h⟩ := exists_deriv_eq_slope f (show a < b by linarith)
    hf.continuous.continuousOn hf.differentiableOn
  have hu := (abs_nonneg _).trans h₁
  have hp : 0 < b-a := by linarith
  refine ⟨y,hy,?_⟩
  rw [E,h,abs_mul,abs_div,abs_of_pos (show 0 < b-a by linarith)]
  calc
    _ ≤ 2 * ((u+u)/δ) := mul_le_mul
      (by rw [abs_of_nonneg (by linarith [hy.1] : 0 ≤ y)]; linarith [hy.2])
      (div_le_div₀ (by positivity) ((abs_sub _ _).trans (add_le_add h₂ h₁)) hd
        (by linarith)) (by positivity) zero_le_two
    _ = _ := by ring

theorem paired_samples (j : ℕ) {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    {δ u r : ℝ} (hd : 0 < δ) (hr : r ≤ 2) (x : Fin (2^(j+1)) → ℝ)
    (hx : ∀ i, x i ∈ Icc 1 r)
    (hs : ∀ i k, i < k → x i + δ ≤ x k) (hu : ∀ i, |f (x i)| ≤ u) :
    ∃ y : Fin (2^j) → ℝ, (∀ i, y i ∈ Icc 1 r) ∧
      (∀ i k, i < k → y i + δ ≤ y k) ∧ (∀ i, |E f (y i)| ≤ u * (4/δ)) := by
  let a : Fin (2^j) → Fin (2^(j+1)) := fun i => ⟨2*i.val,by rw [pow_succ]; omega⟩
  let b : Fin (2^j) → Fin (2^(j+1)) := fun i => ⟨2*i.val+1,by rw [pow_succ]; omega⟩
  have h (i : Fin (2^j)) := pair_step hf hd (hx (a i)).1 ((hx (b i)).2.trans hr)
    (hs (a i) (b i) (Nat.lt_succ_self _)) (hu _) (hu _)
  choose y hy hu' using h
  refine ⟨y,fun i => ⟨(hx _).1.trans (hy i).1.le,(hy i).2.le.trans (hx _).2⟩,?_,hu'⟩
  intro i k hik
  have hbi : b i < a k := by
    change 2*i.val+1 < 2*k.val
    omega
  linarith only [(hy i).2,(hy k).1,hs _ _ hbi]

theorem small_euler_of_samples (j : ℕ) {f : ℝ → ℝ}
    (hf : ∀ k : ℕ, Differentiable ℝ (E^[k] f)) {δ u r : ℝ} (hd : 0 < δ) (hr : r ≤ 2)
    (x : Fin (2^j) → ℝ) (hx : ∀ i, x i ∈ Icc 1 r)
    (hs : ∀ i k, i < k → x i + δ ≤ x k) (hu : ∀ i, |f (x i)| ≤ u) :
    ∃ y ∈ Icc 1 r, |E^[j] f y| ≤ u * (4/δ)^j := by
  induction j generalizing f u with
  | zero =>
    let i : Fin (2^0) := ⟨0,by norm_num⟩
    exact ⟨x i,hx i,by simpa using hu i⟩
  | succ j ih =>
    obtain ⟨y,hy,hy',hu'⟩ := paired_samples j (hf 0) hd hr x hx hs hu
    have he : ∀ k, Differentiable ℝ (E^[k] (E f)) :=
      fun k => by rw [← Function.iterate_succ_apply];exact hf _
    obtain ⟨z,hz,h⟩ := ih he y hy hy' hu'
    exact ⟨z,hz,by rw [Function.iterate_succ_apply,pow_succ',← mul_assoc];exact h⟩

theorem grid_sublevel {f : ℝ → ℝ} (hf : ∀ k : ℕ, Differentiable ℝ (E^[k] f))
    (j N : ℕ) {δ u : ℝ} (hd : 0 < δ) (hr : (N:ℝ)*δ ≤ 1)
    (hl : ∀ y ∈ Icc 1 (1+(N:ℝ)*δ), u * (4/δ)^j < |E^[j] f y|) :
    ((Finset.range N).filter fun i : ℕ => |f (1+(i:ℝ)*δ)| ≤ u).card < 2^j := by
  let s := (Finset.range N).filter fun i : ℕ => |f (1+(i:ℝ)*δ)| ≤ u
  by_contra! h
  have h' : 2^j ≤ s.card := h
  let e : Fin (2^j) → ℕ := fun i => s.orderEmbOfFin rfl (Fin.castLE h' i)
  have he : StrictMono e := (s.orderEmbOfFin rfl).strictMono.comp (Fin.strictMono_castLE h')
  have hm (i : Fin (2^j)) : e i ∈ s := s.orderEmbOfFin_mem rfl _
  let x := fun i => 1+(e i:ℝ)*δ
  have hx (i : Fin (2^j)) : x i ∈ Icc 1 (1+(N:ℝ)*δ) := by
    have hi : e i < N := Finset.mem_range.mp (Finset.mem_filter.mp (hm i)).1
    unfold x
    exact ⟨le_add_of_nonneg_right (by positivity),by gcongr⟩
  have hs : ∀ i k, i < k → x i + δ ≤ x k := by
    intro i k hik
    have hle : (e i:ℝ)+1 ≤ e k := by exact_mod_cast Nat.succ_le_iff.mpr (he hik)
    unfold x
    nlinarith only [mul_le_mul_of_nonneg_right hle hd.le]
  obtain ⟨y,hy,h₀⟩ := small_euler_of_samples j hf hd (by linarith) x hx hs
    (fun i => (Finset.mem_filter.mp (hm i)).2)
  exact (hl y hy).not_ge h₀

#print axioms grid_sublevel
end Flandrin.FixedCount.Radial
