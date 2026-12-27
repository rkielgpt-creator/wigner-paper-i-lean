module
public import ChordDiscriminant

@[expose] public section

/-!
# Quantitative perturbation bound for the planar chord

From the two ordinate power sums and endpoint perturbations, deduce the
frontier bound and uniform holomorphic continuation in `strip.tex` lines
106-120 (fb938a45a05cf407450a491dd586f16e5bdfae40). The constants can be
fixed on any bounded open neighborhood of the two circular endpoints.
-/

open Set
noncomputable section
namespace Wigner.Strip.Chord

variable {V : Set ℂ} {s₁ s₂ : ℂ → ℂ} {a b z : ℂ} {ε M r : ℝ}

/-- The circular power sums are 0 and 2(1-z²). -/
lemma discr_close (hε : ε ≤ 1) (h₁ : ‖s₁ z‖ ≤ ε) (h₂ : ‖s₂ z - 2 * (1 - z ^ 2)‖ ≤ ε) :
    ‖discr s₁ s₂ z - (1 - z ^ 2)‖ ≤ ε := by
  have h : discr s₁ s₂ z - (1 - z ^ 2) =
      (2 * (s₂ z - 2 * (1 - z ^ 2)) - s₁ z ^ 2) / 4 := by
    unfold discr
    ring
  rw [h, norm_div]
  have hfour : ‖(4 : ℂ)‖ = (4 : ℝ) := by norm_num
  rw [hfour, div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_pow, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
  nlinarith [norm_nonneg (s₁ z)]

private lemma weight_close (hz : ‖z‖ ≤ M) (hε : ε ≤ 1)
    (ha : ‖a + 1‖ ≤ ε) (hb : ‖b - 1‖ ≤ ε) :
    ‖weight a b z - (1 - z ^ 2)‖ ≤ (2 * M + 3) * ε := by
  have he : weight a b z - (1 - z ^ 2) = (z - a) * (b - 1) - (a + 1) * (1 - z) := by
    unfold weight
    ring
  have ha' : ‖a‖ ≤ 2 := by
    have h := norm_sub_le (a + 1) 1
    rw [add_sub_cancel_right, norm_one] at h
    linarith
  have hza : ‖z - a‖ ≤ M + 2 := (norm_sub_le _ _).trans (add_le_add hz ha')
  have hz' : ‖1 - z‖ ≤ 1 + M := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    exact add_le_add (le_refl _) hz
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have he₀ := (norm_nonneg _).trans ha
  have h₁ := mul_le_mul hza hb (norm_nonneg _) ((norm_nonneg _).trans hza)
  have h₂ := mul_le_mul ha hz' (norm_nonneg _) he₀
  linarith

private lemma weight_lower (hr : 0 < r) (hε : ε ≤ r)
    (ha : ‖a + 1‖ ≤ ε) (hb : ‖b - 1‖ ≤ ε)
    (hl : 2 * r ≤ ‖z + 1‖) (hu : 2 * r ≤ ‖z - 1‖) :
    r ^ 2 ≤ ‖weight a b z‖ := by
  have hza : r ≤ ‖z - a‖ := by
    have h := norm_sub_norm_le (z + 1) (a + 1)
    rw [add_sub_add_right_eq_sub] at h
    linarith
  have hbz : r ≤ ‖b - z‖ := by
    have h := norm_sub_norm_le (z - 1) (b - 1)
    rw [sub_sub_sub_cancel_right, norm_sub_rev z b] at h
    linarith
  rw [weight, norm_mul, sq]
  exact mul_le_mul hza hbz hr.le (hr.le.trans hza)

/-- On a domain bounded by M whose frontier stays at least 2r from ±1,
the explicit perturbation constant is (2M+4)/r². -/
theorem continuation_estimate (hV : IsOpen V) (hbd : Bornology.IsBounded V)
    (hM : 0 ≤ M) (hr : 0 < r)
    (hsize : ∀ w ∈ frontier V, ‖w‖ ≤ M ∧ 2 * r ≤ ‖w + 1‖ ∧ 2 * r ≤ ‖w - 1‖)
    (hsmall : ε ≤ 1) (hbuf : ε ≤ r) (hη : (2 * M + 4) / r ^ 2 * ε < 1)
    (ha : a ∈ V) (hb : b ∈ V) (hab : a ≠ b)
    (h₁ : DifferentiableOn ℂ s₁ (closure V)) (h₂ : DifferentiableOn ℂ s₂ (closure V))
    (hpow : ∀ w ∈ frontier V, ‖s₁ w‖ ≤ ε ∧ ‖s₂ w - 2 * (1 - w ^ 2)‖ ≤ ε)
    (hla : ‖a + 1‖ ≤ ε) (hub : ‖b - 1‖ ≤ ε)
    (hDa : discr s₁ s₂ a = 0) (hDb : discr s₁ s₂ b = 0) :
    Continuation (discr s₁ s₂) a b V ((2 * M + 4) / r ^ 2 * ε) := by
  refine continuation_of_frontier hV hbd ha hb hab (discr_differentiable h₁ h₂) hDa hDb ?_ hη
  intro w hw
  obtain ⟨h₃, h₄, h₅⟩ := hsize w hw
  obtain ⟨hs, ht⟩ := hpow w hw
  have hε := (norm_nonneg _).trans hla
  calc
    _ ≤ ‖discr s₁ s₂ w - (1 - w ^ 2)‖ + ‖(1 - w ^ 2) - weight a b w‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε + (2 * M + 3) * ε := by
        rw [norm_sub_rev (1 - w ^ 2)]
        exact add_le_add (discr_close hsmall hs ht) (weight_close h₃ hsmall hla hub)
    _ = (2 * M + 4) / r ^ 2 * ε * r ^ 2 := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (weight_lower hr hbuf hla hub h₄ h₅) (by positivity)

/-- On a fixed smaller neighborhood the constants are independent of the
power sums, the direction parameter and the two endpoint locations.
The hypotheses call for the initial contour estimates and two zeros near
±1. Simplicity, exclusion of any additional zeros and branch choice follow. -/
theorem uniform_continuation (hV : IsOpen V) (hbd : Bornology.IsBounded V)
    (hl : (-1 : ℂ) ∈ V) (hu : (1 : ℂ) ∈ V) :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧
      ∀ {ε : ℝ}, ε < ε₀ → ∀ {s₁ s₂ : ℂ → ℂ} {a b : ℂ},
        DifferentiableOn ℂ s₁ (closure V) → DifferentiableOn ℂ s₂ (closure V) →
        (∀ w ∈ frontier V, ‖s₁ w‖ ≤ ε ∧ ‖s₂ w - 2 * (1 - w ^ 2)‖ ≤ ε) →
        ‖a + 1‖ ≤ ε → ‖b - 1‖ ≤ ε → discr s₁ s₂ a = 0 → discr s₁ s₂ b = 0 →
        Continuation (discr s₁ s₂) a b V (C * ε) := by
  obtain ⟨M, hM⟩ := hbd.closure.exists_norm_le
  have hM₀ := (norm_nonneg (1 : ℂ)).trans (hM _ (subset_closure hu))
  obtain ⟨l, hl₀, hlV⟩ := Metric.isOpen_iff.mp hV _ hl
  obtain ⟨u, hu₀, huV⟩ := Metric.isOpen_iff.mp hV _ hu
  let r := min l u / 2
  have hr : 0 < r := by unfold r; positivity
  have hrl : 2 * r ≤ l := by unfold r; linarith [min_le_left l u]
  have hru : 2 * r ≤ u := by unfold r; linarith [min_le_right l u]
  have hsize (w : ℂ) (hw : w ∈ frontier V) :
      ‖w‖ ≤ M ∧ 2 * r ≤ ‖w + 1‖ ∧ 2 * r ≤ ‖w - 1‖ := by
    rw [hV.frontier_eq] at hw
    refine ⟨hM w hw.1, hrl.trans ?_, hru.trans ?_⟩
    · by_contra! h
      exact hw.2 (hlV (by simpa [Metric.mem_ball, dist_eq_norm] using h))
    · by_contra! h
      exact hw.2 (huV (by simpa [Metric.mem_ball, dist_eq_norm] using h))
  let C := (2 * M + 4) / r ^ 2
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, min 1 (min r (1 / C)), hC, by positivity, ?_⟩
  intro ε hε s₁ s₂ a b h₁ h₂ hp ha hb hDa hDb
  obtain ⟨hsmall, hrest⟩ := lt_min_iff.mp hε
  obtain ⟨hbuf, hη⟩ := lt_min_iff.mp hrest
  have haV : a ∈ V := by
    apply hlV
    rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add]
    linarith
  have hbV : b ∈ V := by
    apply huV
    rw [Metric.mem_ball, dist_eq_norm]
    linarith
  have hab : a ≠ b := by
    rintro rfl
    have h := norm_sub_le (a + 1) (a - 1)
    rw [show a + 1 - (a - 1) = 2 by ring, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num] at h
    linarith
  exact continuation_estimate hV hbd hM₀ hr hsize hsmall.le hbuf.le
    (by rw [mul_comm]; exact (lt_div_iff₀ hC).mp hη) haV hbV hab h₁ h₂ hp ha hb hDa hDb

#print axioms discr_close
#print axioms continuation_estimate
#print axioms uniform_continuation

end Wigner.Strip.Chord
