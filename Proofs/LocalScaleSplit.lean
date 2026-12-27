module
public import WignerSupplementInputBandDyadicDot

@[expose] public section

/-! The dyadic decomposition on an arbitrary finite mask, with the
transition index chosen by the actual energy and initial radius. -/

noncomputable section
namespace Wigner.SupplementPV
open Finset Filter

def scale (r : ℝ) (j : ℕ) : ℝ := r * (1/2:ℝ)^j
def scaleEnergy (N r : ℝ) (j : ℕ) : ℝ := N * (scale r j)^3

theorem scale_pos {r : ℝ} (hr : 0 < r) (j : ℕ) : 0 < scale r j := by
  unfold scale
  positivity

theorem scale_le {r : ℝ} (hr : 0 ≤ r) (j : ℕ) : scale r j ≤ r := by
  exact mul_le_of_le_one_right hr (pow_le_one₀ (by norm_num) (by norm_num))

theorem scaleEnergy_add (N r : ℝ) (j k : ℕ) :
    scaleEnergy N r (j+k) = scaleEnergy N r j * (1/8:ℝ)^k := by
  rw [scaleEnergy,scaleEnergy,scale,scale,pow_add,mul_pow,mul_pow,
    ← pow_mul (1/2:ℝ) k 3,Nat.mul_comm k,pow_mul (1/2:ℝ) 3 k]
  norm_num
  ring

theorem scale_transition (N r : ℝ) :
    ∃ m : ℕ, scaleEnergy N r m ≤ 1 ∧ ∀ j < m,
      (2:ℝ)^(3*(m-j-1)) ≤ scaleEnergy N r j ∧ scaleEnergy N r j ≤ (8:ℝ)^(m-j) := by
  have h : Tendsto (scaleEnergy N r) atTop (nhds 0) := by
    have he : scaleEnergy N r = fun j => scaleEnergy N r 0 * (1/8:ℝ)^j :=
      funext fun j => by simpa only [zero_add] using scaleEnergy_add N r 0 j
    rw [he]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num)).const_mul (scaleEnergy N r 0)
  have hex : ∃ j, scaleEnergy N r j ≤ 1 := (h.eventually (ge_mem_nhds (by norm_num))).exists
  let m := Nat.find hex
  have hm : scaleEnergy N r m ≤ 1 := Nat.find_spec hex
  refine ⟨m,hm,fun j hj => ?_⟩
  have h' : 1 < scaleEnergy N r (m-1) :=
    lt_of_not_ge (Nat.find_min hex (show m-1 < m by omega))
  rw [show m-1 = j+(m-j-1) by omega,scaleEnergy_add] at h'
  rw [show m = j+(m-j) by omega,scaleEnergy_add] at hm
  rw [one_div,inv_pow,← div_eq_mul_inv,lt_div_iff₀ (by positivity),one_mul] at h'
  rw [one_div,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul] at hm
  rw [pow_mul]
  norm_num
  exact ⟨h'.le,hm⟩

private theorem sum_mask {E : Type*} [SeminormedAddCommGroup E]
    (s : Finset (ℕ × ℕ)) (e : ℕ × ℕ → E) (f : ℕ × ℕ → ℕ × ℕ)
    (hf : Set.InjOn f s) (w : ℕ × ℕ → ℝ) {C B : ℝ} (hC : 0 ≤ C)
    (he : ∀ p ∈ s, ‖e p‖ ≤ C * w (f p))
    (hw : (∑ q ∈ s.image f, w q) ≤ B) :
    ‖∑ p ∈ s, e p‖ ≤ C * B := by
  apply (norm_sum_le s e).trans
  apply (sum_le_sum he).trans
  rw [← mul_sum,← sum_image hf]
  exact mul_le_mul_of_nonneg_left hw hC

private theorem sum_early {E : Type*} [SeminormedAddCommGroup E]
    (N r : ℝ) (m : ℕ) (hm : scaleEnergy N r m ≤ 1)
    (s : Finset (ℕ × ℕ)) (e : ℕ × ℕ → E)
    (hs : ∀ p ∈ s, m ≤ p.1) {C : ℝ} (hC : 0 ≤ C)
    (he : ∀ p ∈ s, ‖e p‖ ≤ C * (scaleEnergy N r p.1 * (1/2:ℝ)^p.2)) :
    ‖∑ p ∈ s, e p‖ ≤ C * (16/7) := by
  let f : ℕ × ℕ → ℕ × ℕ := fun p => (p.1-m,p.2)
  apply sum_mask s e f _ (fun q => (1/8:ℝ)^q.1*(1/2:ℝ)^q.2) hC _
    (small_comparison_dyadic_sum_dot _)
  · intro p hp q hq hpq
    have h₁ := hs p hp
    have h₂ := hs q hq
    simp only [f,Prod.mk.injEq] at hpq
    apply Prod.ext <;> omega
  · intro p hp
    refine (he p hp).trans (mul_le_mul_of_nonneg_left ?_ hC)
    dsimp [f]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    conv_lhs => rw [← Nat.add_sub_of_le (hs p hp),scaleEnergy_add]
    exact mul_le_of_le_one_left (by positivity) hm

private theorem sum_late {E : Type*} [SeminormedAddCommGroup E]
    (N r : ℝ) (m : ℕ) (hm : ∀ j < m, scaleEnergy N r j ≤ (8:ℝ)^(m-j))
    (s : Finset (ℕ × ℕ)) (e : ℕ × ℕ → E)
    (hs : ∀ p ∈ s, p.1 < m ∧ 4*(m-p.1) ≤ p.2) {C : ℝ} (hC : 0 ≤ C)
    (he : ∀ p ∈ s, ‖e p‖ ≤ C * (scaleEnergy N r p.1 * (1/2:ℝ)^p.2)) :
    ‖∑ p ∈ s, e p‖ ≤ C * 2 := by
  let f : ℕ × ℕ → ℕ × ℕ := fun p => (m-p.1-1,p.2-4*(m-p.1))
  apply sum_mask s e f _ (fun q => (1/2:ℝ)^(q.1+1)*(1/2:ℝ)^q.2) hC _
    (large_comparison_dyadic_sum_dot _)
  · intro p hp q hq hpq
    have h₁ := hs p hp
    have h₂ := hs q hq
    simp only [f,Prod.mk.injEq] at hpq
    apply Prod.ext <;> omega
  · intro p hp
    have h := hs p hp
    refine (he p hp).trans (mul_le_mul_of_nonneg_left ?_ hC)
    refine (mul_le_mul_of_nonneg_right (hm p.1 h.1) (by positivity : 0 ≤ (1/2:ℝ)^p.2)).trans_eq ?_
    dsimp [f]
    rw [show m-p.1-1+1 = m-p.1 by omega]
    conv_lhs => rw [← Nat.add_sub_of_le h.2,pow_add,pow_mul]
    rw [← mul_assoc,← mul_pow]
    norm_num

private theorem sum_high {E : Type*} [SeminormedAddCommGroup E]
    (N r : ℝ) (m : ℕ) (hm : ∀ j < m, (2:ℝ)^(3*(m-j-1)) ≤ scaleEnergy N r j)
    (s : Finset (ℕ × ℕ)) (e : ℕ × ℕ → E)
    (hs : ∀ p ∈ s, p.1 < m ∧ p.2 < 4*(m-p.1)) {C : ℝ} (hC : 0 ≤ C)
    (he : ∀ p ∈ s, ‖e p‖ ≤ C * (1 + scaleEnergy N r p.1)^(-1/8:ℝ)) :
    ‖∑ p ∈ s, e p‖ ≤ C * (4/(1-highEnergyRatioDot)^2) := by
  let f : ℕ × ℕ → ℕ × ℕ := fun p => (m-p.1-1,p.2)
  refine sum_mask s e f ?_ (fun q => highEnergyRatioDot^q.1) hC ?_
    (triangular_high_energy_sum_dot _ highEnergyRatio_pos_lt_one_dot.1.le
      highEnergyRatio_pos_lt_one_dot.2 _ ?_)
  · intro p hp q hq hpq
    have h₁ := hs p hp
    have h₂ := hs q hq
    simp only [f,Prod.mk.injEq] at hpq
    apply Prod.ext <;> omega
  · intro p hp
    exact (he p hp).trans (mul_le_mul_of_nonneg_left
      (high_energy_dyadic_majorant_dot _ _ (hm p.1 (hs p hp).1)) hC)
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    have h := hs p hp
    dsimp [f]
    omega

/-- Only a single comparison sum is charged, over the union of the
two ranges where the comparison error is summable. -/
theorem dyadic_mask_bound {E : Type*} [SeminormedAddCommGroup E] (N r : ℝ)
    (s : Finset (ℕ × ℕ)) (F G : ℕ × ℕ → E)
    {C₀ C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hcomp : ∀ t ⊆ s, ‖∑ p ∈ t, G p‖ ≤ C₀)
    (hdiff : ∀ p ∈ s, ‖F p - G p‖ ≤ C₁ * (scaleEnergy N r p.1 * (1/2:ℝ)^p.2))
    (hhigh : ∀ p ∈ s, ‖F p‖ ≤ C₂ * (1 + scaleEnergy N r p.1)^(-1/8:ℝ)) :
    ‖∑ p ∈ s, F p‖ ≤ C₀ + C₁*(16/7+2) + C₂*(4/(1-highEnergyRatioDot)^2) := by
  obtain ⟨m,hm,hj⟩ := scale_transition N r
  let A := s.filter fun p => m ≤ p.1
  let D := s.filter fun p => ¬ m ≤ p.1
  let B := D.filter fun p => 4*(m-p.1) ≤ p.2
  let H := D.filter fun p => ¬ 4*(m-p.1) ≤ p.2
  have hA : A ⊆ s := filter_subset _ _
  have hD : D ⊆ s := filter_subset _ _
  have hB : B ⊆ D := filter_subset _ _
  have hH : H ⊆ D := filter_subset _ _
  have hAB : Disjoint A B := by
    exact disjoint_left.mpr fun _ ha hb =>
      (mem_filter.mp (hB hb)).2 (mem_filter.mp ha).2
  let e := fun p => F p - G p
  have h₀ := hcomp (A ∪ B) (union_subset hA (hB.trans hD))
  have h₁ := sum_early N r m hm A e (fun _ hp => (mem_filter.mp hp).2) hC₁
    (fun p hp => hdiff p (hA hp))
  have h₂ := sum_late N r m (fun j hj' => (hj j hj').2) B e
    (fun _ hp => ⟨lt_of_not_ge (mem_filter.mp (hB hp)).2,(mem_filter.mp hp).2⟩) hC₁
    (fun p hp => hdiff p (hD (hB hp)))
  have h₃ := sum_high N r m (fun j hj' => (hj j hj').1) H F
    (fun _ hp => ⟨lt_of_not_ge (mem_filter.mp (hH hp)).2,
      lt_of_not_ge (mem_filter.mp hp).2⟩) hC₂ (fun p hp => hhigh p (hD (hH hp)))
  have hs : ∑ p ∈ A, F p + ∑ p ∈ D, F p = ∑ p ∈ s, F p :=
    sum_filter_add_sum_filter_not s _ F
  have hd : ∑ p ∈ B, F p + ∑ p ∈ H, F p = ∑ p ∈ D, F p :=
    sum_filter_add_sum_filter_not D _ F
  have heq : ∑ p ∈ s, F p = (∑ p ∈ A ∪ B, G p) +
      (∑ p ∈ A, e p) + (∑ p ∈ B, e p) + (∑ p ∈ H, F p) := by
    rw [← hs,← hd,sum_union hAB]
    simp only [e,sum_sub_distrib]
    abel
  rw [heq]
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h₀ h₁)) h₂))
    h₃).trans_eq (by ring))

#print axioms scale_transition
#print axioms dyadic_mask_bound
end Wigner.SupplementPV
