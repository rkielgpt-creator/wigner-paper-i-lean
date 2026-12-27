module
public import ChordLength

@[expose] public section

/-!
# Locating both complex zeros without a root count

The one-variable zero step in `strip.tex` lines 106-120 at
fb938a45a05cf407450a491dd586f16e5bdfae40. For this step a minimum-modulus
argument on two small disks suffices. After removing one zero from each
disk, the bound on the quotient excludes every additional zero and every
multiplicity. This avoids any choice of analytic root labels.
-/

open Set Metric
open scoped Topology
noncomputable section
namespace Wigner.Strip.Chord

variable {c z : ℂ} {D : ℂ → ℂ} {V : Set ℂ} {r ε : ℝ}

private lemma model_lower (hc : c ^ 2 = 1) (hn : ‖c‖ = 1) (hz : ‖z - c‖ ≤ 1) :
    ‖z - c‖ ≤ ‖1 - z ^ 2‖ := by
  have h := norm_sub_norm_le (2 * c) (c + z)
  rw [norm_mul, hn, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num,
    show 2 * c - (c + z) = c - z by ring, norm_sub_rev c z] at h
  rw [show (1 : ℂ) - z ^ 2 = (c + z) * (c - z) by rw [← sq_sub_sq, hc],
    norm_mul, norm_sub_rev c z]
  exact le_mul_of_one_le_left (norm_nonneg _) (by linarith)

/-- If the disk error is less than half the radius then a zero lies
within the error tolerance of the model zero. -/
theorem exists_zero_near (hc : c ^ 2 = 1) (hn : ‖c‖ = 1)
    (hr : 0 < r) (hr' : r ≤ 1) (hsub : closedBall c r ⊆ V)
    (hD : DifferentiableOn ℂ D V) (hε : 2 * ε < r)
    (hclose : ∀ w ∈ V, ‖D w - (1 - w ^ 2)‖ ≤ ε) :
    ∃ w ∈ V, D w = 0 ∧ ‖w - c‖ ≤ ε := by
  have hV : closure (ball c r) ⊆ V := closure_ball_subset_closedBall.trans hsub
  have hc' : c ∈ closure (ball c r) := subset_closure (mem_ball_self hr)
  have hlo : ‖D c‖ ≤ ε := by simpa only [hc, sub_self, sub_zero] using hclose c (hV hc')
  have hex : ∃ w ∈ closure (ball c r), D w = 0 := by
    by_contra! h
    have hi := ((hD.mono hV).inv h).diffContOnCl
    obtain ⟨w, hw, hm⟩ := Complex.exists_mem_frontier_isMaxOn_norm isBounded_ball
      ⟨c, mem_ball_self hr⟩ hi
    have hw' := frontier_subset_closure hw
    have hrw : ‖w - c‖ = r := by
      rw [← dist_eq_norm]
      exact mem_sphere.mp (frontier_ball_subset_sphere hw)
    have inv_ineq : ‖D c‖⁻¹ ≤ ‖D w‖⁻¹ := by
      simpa only [Function.comp_apply, Pi.inv_apply, norm_inv, Set.mem_ofPred_eq] using hm hc'
    have hmin := (inv_le_inv₀ (norm_pos_iff.mpr (h c hc'))
      (norm_pos_iff.mpr (h w hw'))).mp inv_ineq
    have hbound := model_lower hc hn (hrw.le.trans hr')
    have hnorm := norm_sub_norm_le (1 - w ^ 2) (D w)
    rw [norm_sub_rev (1 - w ^ 2) (D w)] at hnorm
    linarith [hclose w (hV hw')]
  obtain ⟨w, hw, hzero⟩ := hex
  refine ⟨w, hV hw, hzero, ?_⟩
  have hl : ‖w - c‖ ≤ r := by
    rw [← dist_eq_norm]
    exact mem_closedBall.mp (closure_ball_subset_closedBall hw)
  refine (model_lower hc hn (hl.trans hr')).trans ?_
  simpa only [hzero, zero_sub, norm_neg] using hclose w (hV hw)

/-- For each fixed direction both endpoint zeros and the entire factor
follow from just the holomorphic power sums and their circular frontier
estimates. The perturbation constants work for every such pair of sums. -/
theorem uniform_complex_chords (hV : IsOpen V) (hbd : Bornology.IsBounded V)
    (hl : (-1 : ℂ) ∈ V) (hu : (1 : ℂ) ∈ V) :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧
      ∀ {ε : ℝ}, ε < ε₀ → ∀ {s₁ s₂ : ℂ → ℂ},
        DifferentiableOn ℂ s₁ (closure V) → DifferentiableOn ℂ s₂ (closure V) →
        (∀ w ∈ frontier V, ‖s₁ w‖ ≤ ε ∧ ‖s₂ w - 2 * (1 - w ^ 2)‖ ≤ ε) →
        ∃ a b : ℂ, a ∈ V ∧ b ∈ V ∧ a ≠ b ∧ ‖a + 1‖ ≤ ε ∧ ‖b - 1‖ ≤ ε ∧
          discr s₁ s₂ a = 0 ∧ discr s₁ s₂ b = 0 ∧
          Continuation (discr s₁ s₂) a b V (C * ε) := by
  obtain ⟨C, ε₀, hC, hε₀, h⟩ := uniform_continuation hV hbd hl hu
  obtain ⟨l, hl₀, hlV⟩ := nhds_basis_closedBall.mem_iff.mp (hV.mem_nhds hl)
  obtain ⟨u, hu₀, huV⟩ := nhds_basis_closedBall.mem_iff.mp (hV.mem_nhds hu)
  let r := min 1 (min l u)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := min_le_left _ _
  have hleft : closedBall (-1 : ℂ) r ⊆ V :=
    (closedBall_subset_closedBall (le_trans (min_le_right _ _) (min_le_left _ _))).trans hlV
  have hright : closedBall (1 : ℂ) r ⊆ V :=
    (closedBall_subset_closedBall (le_trans (min_le_right _ _) (min_le_right _ _))).trans huV
  refine ⟨C, min ε₀ (r / 2), hC, by positivity, ?_⟩
  intro ε hε s₁ s₂ h₁ h₂ hp
  obtain ⟨hsmall, hbuf⟩ := lt_min_iff.mp hε
  have hε' : 2 * ε < r := by linarith
  have hd := (discr_differentiable h₁ h₂).mono (subset_closure (s := V))
  have hclose (w : ℂ) (hw : w ∈ V) :=
    discr_close_closure hbd (by linarith : ε ≤ 1) h₁ h₂ hp (subset_closure hw)
  obtain ⟨a, ha, hDa, hla⟩ := exists_zero_near (by norm_num) (by simp)
    hr hr' hleft hd hε' hclose
  obtain ⟨b, hb, hDb, hub⟩ := exists_zero_near (by norm_num) (by simp)
    hr hr' hright hd hε' hclose
  rw [sub_neg_eq_add] at hla
  have hab : a ≠ b := by
    rintro rfl
    have he := norm_sub_le (a + 1) (a - 1)
    rw [show a + 1 - (a - 1) = 2 by ring, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num] at he
    linarith
  exact ⟨a, b, ha, hb, hab, hla, hub, hDa, hDb, h hsmall h₁ h₂ hp hla hub hDa hDb⟩

#print axioms exists_zero_near
#print axioms uniform_complex_chords

end Wigner.Strip.Chord
