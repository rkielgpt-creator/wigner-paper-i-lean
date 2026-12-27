module
public import ChordBounds

@[expose] public section

/-!
# Positive real chord lengths on the fixed complex neighborhood

The real slice of `strip.tex` lines 99-120 and the input to `setup.tex`
lines 106-111 at fb938a45a05cf407450a491dd586f16e5bdfae40. The input on
an interior line is an unordered pair of real ordinate values. At each
projected endpoint the two ordinates coincide. No regularity of the
individual roots is assumed.
-/

open Set
noncomputable section
namespace Wigner.Strip.Chord

variable {V : Set ℂ} {s₁ s₂ : ℂ → ℂ} {a b x u v η : ℝ}

/-- The positive-real branch gives the length, independently of how the
intersections were enumerated. -/
theorem Continuation.real_chord (h : Continuation (discr s₁ s₂) a b V η)
    (hx : x ∈ Ioo a b) (hxV : (x : ℂ) ∈ V)
    (h₁ : s₁ x = (u : ℂ) + v) (h₂ : s₂ x = (u : ℂ) ^ 2 + (v : ℂ) ^ 2) :
    (factor (discr s₁ s₂) a b x).im = 0 ∧
      |u - v| = 2 * Real.sqrt ((x - a) * (b - x)) * (factor (discr s₁ s₂) a b x).re := by
  let g := factor (discr s₁ s₂) a b x
  have hg : 0 < g.re := h.positive _ (subset_closure hxV)
  have hw : 0 < (x - a) * (b - x) :=
    mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
  have he : ((((u - v) ^ 2 / 4 : ℝ)) : ℂ) =
      (((x - a) * (b - x) : ℝ) : ℂ) * g ^ 2 := by
    push_cast
    exact (discr_eq h₁ h₂).symm.trans (h.identity _)
  have hi := congrArg Complex.im he
  rw [Complex.ofReal_im, Complex.im_ofReal_mul] at hi
  simp only [pow_two, Complex.mul_im] at hi
  have him : g.im = 0 := by
    have ht : g.re * g.im + g.im * g.re = 0 :=
      (mul_eq_zero.mp hi.symm).resolve_left hw.ne'
    exact (mul_eq_zero.mp (show g.re * g.im = 0 by linarith)).resolve_left hg.ne'
  have hr := congrArg Complex.re he
  rw [Complex.ofReal_re, Complex.re_ofReal_mul] at hr
  simp only [pow_two, Complex.mul_re,
    him, zero_mul, sub_zero] at hr
  refine ⟨him, (sq_eq_sq₀ (abs_nonneg _) (show 0 ≤
    2 * Real.sqrt ((x - a) * (b - x)) * g.re by positivity)).mp ?_⟩
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hw.le]
  linarith

/-- Real-valuedness persists through both endpoints by continuity. The
strict positivity at the endpoints comes from the complex perturbation
estimate, since strict inequalities alone need not persist under limits. -/
theorem Continuation.real_segment (h : Continuation (discr s₁ s₂) a b V η)
    (hab : a < b) (hseg : ∀ y ∈ Icc a b, (y : ℂ) ∈ V)
    (hreal : ∀ y ∈ Ioo a b, ∃ u v : ℝ,
      s₁ y = (u : ℂ) + v ∧ s₂ y = (u : ℂ) ^ 2 + (v : ℂ) ^ 2) :
    ∀ y ∈ Icc a b, (factor (discr s₁ s₂) a b y).im = 0 ∧
      0 < (factor (discr s₁ s₂) a b y).re := by
  let f (y : ℝ) := (factor (discr s₁ s₂) a b y).im
  have hmap : MapsTo f (Ioo a b) {0} := by
    intro y hy
    obtain ⟨u, v, h₁, h₂⟩ := hreal y hy
    exact (h.real_chord hy (hseg _ (Ioo_subset_Icc_self hy)) h₁ h₂).1
  have hcont : ContinuousOn f (closure (Ioo a b)) := by
    rw [closure_Ioo hab.ne]
    exact Complex.continuous_im.comp_continuousOn
      (h.analytic.continuousOn.comp Complex.continuous_ofReal.continuousOn
        (fun {y} hy => hseg y hy))
  have hclosed := hmap.closure_of_continuousOn hcont
  rw [closure_Ioo hab.ne, closure_singleton] at hclosed
  intro y hy
  exact ⟨hclosed hy, h.positive _ (subset_closure (hseg _ hy))⟩

/-- The same power-sum error on the frontier bounds the discriminant on
the whole closure, so a real endpoint zero is close to the matching pole. -/
lemma discr_close_closure {ε : ℝ} (hbd : Bornology.IsBounded V) (hε : ε ≤ 1)
    (h₁ : DifferentiableOn ℂ s₁ (closure V)) (h₂ : DifferentiableOn ℂ s₂ (closure V))
    (hpow : ∀ w ∈ frontier V, ‖s₁ w‖ ≤ ε ∧ ‖s₂ w - 2 * (1 - w ^ 2)‖ ≤ ε)
    {z : ℂ} (hz : z ∈ closure V) :
    ‖discr s₁ s₂ z - (1 - z ^ 2)‖ ≤ ε := by
  have hd : DifferentiableOn ℂ (fun w : ℂ => 1 - w ^ 2) (closure V) := by fun_prop
  exact Complex.norm_le_of_forall_mem_frontier_norm_le hbd
    ((discr_differentiable h₁ h₂).sub hd).diffContOnCl
    (fun w hw => discr_close hε (hpow w hw).1 (hpow w hw).2) hz

lemma endpoint_distance {ε : ℝ}
    (h : ‖discr s₁ s₂ x - (1 - (x : ℂ) ^ 2)‖ ≤ ε)
    (hz : discr s₁ s₂ x = 0) :
    (x ≤ 0 → ‖(x : ℂ) + 1‖ ≤ ε) ∧ (0 ≤ x → ‖(x : ℂ) - 1‖ ≤ ε) := by
  rw [hz, zero_sub, norm_neg, show 1 - (x : ℂ) ^ 2 =
    ((x : ℂ) + 1) * (1 - x) by ring, norm_mul] at h
  constructor
  · intro hx
    refine le_trans (le_mul_of_one_le_right (norm_nonneg _) ?_) h
    refine le_trans ?_ (Complex.re_le_norm _)
    simp [hx]
  · intro hx
    rw [norm_sub_rev]
    refine le_trans (le_mul_of_one_le_left (norm_nonneg _) ?_) h
    refine le_trans ?_ (Complex.re_le_norm _)
    simp [hx]

/-- Uniform real chord theorem. The closed projection interval lies in V
and straddles 0. We assume the power-sum contour estimates on its complex
frontier, double ordinates at the two extremizers, and real intersections
inside. No zero estimate, simple-root condition or branch data are inputs. -/
theorem uniform_real_chords (hV : IsOpen V) (hbd : Bornology.IsBounded V)
    (hl : (-1 : ℂ) ∈ V) (hu : (1 : ℂ) ∈ V) :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧
      ∀ {ε : ℝ}, ε < ε₀ → ∀ {s₁ s₂ : ℂ → ℂ} {a b : ℝ},
        DifferentiableOn ℂ s₁ (closure V) → DifferentiableOn ℂ s₂ (closure V) →
        (∀ w ∈ frontier V, ‖s₁ w‖ ≤ ε ∧ ‖s₂ w - 2 * (1 - w ^ 2)‖ ≤ ε) →
        a < 0 → 0 < b → (∀ y ∈ Icc a b, (y : ℂ) ∈ V) →
        (∃ t : ℂ, s₁ a = t + t ∧ s₂ a = t ^ 2 + t ^ 2) →
        (∃ t : ℂ, s₁ b = t + t ∧ s₂ b = t ^ 2 + t ^ 2) →
        (∀ y ∈ Ioo a b, ∃ u v : ℝ, s₁ y = (u : ℂ) + v ∧ s₂ y = (u : ℂ) ^ 2 + (v : ℂ) ^ 2) →
        Continuation (discr s₁ s₂) a b V (C * ε) ∧
        (∀ y ∈ Icc a b, (factor (discr s₁ s₂) a b y).im = 0 ∧
          0 < (factor (discr s₁ s₂) a b y).re) ∧
        (∀ y ∈ Ioo a b, ∀ u v : ℝ,
          s₁ y = (u : ℂ) + v → s₂ y = (u : ℂ) ^ 2 + (v : ℂ) ^ 2 →
          |u - v| = 2 * Real.sqrt ((y - a) * (b - y)) * (factor (discr s₁ s₂) a b y).re) := by
  obtain ⟨C, ε₀, hC, hε₀, h⟩ := uniform_continuation hV hbd hl hu
  refine ⟨C, min ε₀ 1, hC, by positivity, ?_⟩
  intro ε hε s₁ s₂ a b h₁ h₂ hpow ha hb hseg hea heb hreal
  obtain ⟨u, hu₁, hu₂⟩ := hea
  obtain ⟨v, hv₁, hv₂⟩ := heb
  have hDa := discr_double hu₁ hu₂
  have hDb := discr_double hv₁ hv₂
  have hab := ha.trans hb
  have hd := fun {z : ℂ} => discr_close_closure (z := z) hbd
    (lt_min_iff.mp hε).2.le h₁ h₂ hpow
  have hla := (endpoint_distance
    (hd (subset_closure (hseg a (left_mem_Icc.mpr hab.le)))) hDa).1 ha.le
  have hub := (endpoint_distance
    (hd (subset_closure (hseg b (right_mem_Icc.mpr hab.le)))) hDb).2 hb.le
  have hc := h (lt_min_iff.mp hε).1 h₁ h₂ hpow hla hub hDa hDb
  refine ⟨hc, hc.real_segment hab hseg hreal, ?_⟩
  intro y hy u' v' hu' hv'
  exact (hc.real_chord hy (hseg y (Ioo_subset_Icc_self hy)) hu' hv').2

#print axioms Continuation.real_chord
#print axioms Continuation.real_segment
#print axioms discr_close_closure
#print axioms endpoint_distance
#print axioms uniform_real_chords

end Wigner.Strip.Chord
