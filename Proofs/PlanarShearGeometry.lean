module
public import ShearAffinePerimeter
public import Mathlib.Analysis.Convex.Strict

@[expose] public section

/-!
# Geometry of the quadratic shear

OUR-ADAPTATION of the geometric assertions preceding §1 of the Astra 6.3
rigidity researcher's `research/planar-quadratic-shear-all-dilations.md`
(ad762bdcbb1f5a5fc67bc9b81f14acb0f9e21289). We work with the same closed
mask as `ShearAffinePerimeter`. The proof of strict convexity uses the
variance identity for two points. The obstruction to an ellipse uses four
points to rule out every possible center of symmetry.
-/

noncomputable section

open Real Set

namespace Wigner.Shear

private theorem abs_fst_le {ε : ℝ} {z : ℝ × ℝ} (hz : z ∈ oval ε) : |z.1| ≤ 1 :=
  (sq_le_one_iff_abs_le_one z.1).mp (le_trans (le_add_of_nonneg_right (sq_nonneg _)) hz)

private theorem abs_unsheared_le {ε : ℝ} {z : ℝ × ℝ} (hz : z ∈ oval ε) :
    |z.2 - ε * z.1 ^ 2| ≤ 1 :=
  (sq_le_one_iff_abs_le_one _).mp (le_trans (le_add_of_nonneg_left (sq_nonneg _)) hz)

theorem isCompact_oval (ε : ℝ) : IsCompact (oval ε) := by
  have hc : IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc (-(1 + |ε|)) (1 + |ε|)) :=
    isCompact_Icc.prod isCompact_Icc
  refine hc.of_isClosed_subset (isClosed_le (by fun_prop) continuous_const) ?_
  intro z hz
  have hx := abs_fst_le hz
  refine ⟨abs_le.mp hx, abs_le.mp ?_⟩
  calc
    |z.2| = |z.2 - ε * z.1 ^ 2 + ε * z.1 ^ 2| := by rw [sub_add_cancel]
    _ ≤ |z.2 - ε * z.1 ^ 2| + |ε * z.1 ^ 2| := abs_add_le _ _
    _ ≤ 1 + |ε| := by
      apply add_le_add (abs_unsheared_le hz)
      rw [abs_mul, abs_pow]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hx)

private theorem mem_interior_of_lt {ε : ℝ} {z : ℝ × ℝ}
    (hz : z.1 ^ 2 + (z.2 - ε * z.1 ^ 2) ^ 2 < 1) : z ∈ interior (oval ε) := by
  have hs : {w : ℝ × ℝ | w.1 ^ 2 + (w.2 - ε * w.1 ^ 2) ^ 2 < 1} ⊆ oval ε :=
    fun w h => show w.1 ^ 2 + (w.2 - ε * w.1 ^ 2) ^ 2 ≤ 1 from le_of_lt h
  exact interior_maximal hs (isOpen_lt (by fun_prop) continuous_const) hz

theorem zero_mem_interior (ε : ℝ) : (0 : ℝ × ℝ) ∈ interior (oval ε) := by
  apply mem_interior_of_lt
  simp

private theorem variance {a b : ℝ} (hab : a + b = 1) (x y : ℝ) :
    (a * x + b * y) ^ 2 + a * b * (x - y) ^ 2 = a * x ^ 2 + b * y ^ 2 := by
  linarith only [congrArg (fun r => r * (a * x ^ 2 + b * y ^ 2)) hab]

/-- The shift of a chord in the vertical direction costs strictly less
than the horizontal variance whenever that variance is positive. -/
private theorem shift_lt {ε u d : ℝ} (hε : |ε| < 1 / 2) (hd : 0 < d) (hu : u ^ 2 + d ≤ 1) :
    (u + ε * d) ^ 2 < u ^ 2 + d := by
  have h1 : |u| + d / 2 ≤ 1 := by
    nlinarith [sq_abs u, sq_nonneg (|u| - 1)]
  have h2 : |u + ε * d| < 1 := by
    apply lt_of_le_of_lt (abs_add_le _ _)
    rw [abs_mul, abs_of_pos hd]
    linarith [mul_lt_mul_of_pos_right hε hd]
  have h3 : |u + (u + ε * d)| ≤ 2 :=
    (abs_add_le _ _).trans (by linarith)
  have h4 : ε * (u + (u + ε * d)) < 1 := by
    apply lt_of_le_of_lt (le_abs_self _)
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left h3 (abs_nonneg _)).trans_lt (by linarith)
  linarith only [mul_lt_mul_of_pos_right h4 hd]

private theorem mixed_disk_lt {ε a b x y u v : ℝ} (hε : |ε| < 1 / 2)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hx : x ^ 2 + u ^ 2 ≤ 1) (hy : y ^ 2 + v ^ 2 ≤ 1)
    (hne : x ≠ y ∨ u ≠ v) :
    (a * x + b * y) ^ 2 + (a * u + b * v + ε * (a * b * (x - y) ^ 2)) ^ 2 < 1 := by
  have hvar : (a * x + b * y) ^ 2 + (a * u + b * v) ^ 2 +
      a * b * (x - y) ^ 2 + a * b * (u - v) ^ 2 ≤ 1 := by
    linarith only [variance hab x y, variance hab u v, hab,
      mul_le_mul_of_nonneg_left hx ha.le, mul_le_mul_of_nonneg_left hy hb.le]
  by_cases he : x = y
  · have hne' := hne.resolve_left (not_not.mpr he)
    have hd := mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne'))
    simp only [he, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero] at hvar ⊢
    linarith only [hvar, hd]
  · have hd := mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr he))
    have hd' : 0 ≤ a * b * (u - v) ^ 2 := by positivity
    have hu : (a * u + b * v) ^ 2 + a * b * (x - y) ^ 2 ≤ 1 := by
      linarith only [hvar, hd', sq_nonneg (a * x + b * y)]
    linarith only [hvar, hd', shift_lt hε hd hu]

theorem strictConvex_oval {ε : ℝ} (hε : |ε| < 1 / 2) : StrictConvex ℝ (oval ε) := by
  intro z hz w hw hne a b ha hb hab
  apply mem_interior_of_lt
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have hshift : a * z.2 + b * w.2 - ε * (a * z.1 + b * w.1) ^ 2 =
      a * (z.2 - ε * z.1 ^ 2) + b * (w.2 - ε * w.1 ^ 2) + ε * (a * b * (z.1 - w.1) ^ 2) := by
    linarith only [congrArg (fun r => ε * r) (variance hab z.1 w.1)]
  rw [hshift]
  apply mixed_disk_lt hε ha hb hab hz hw
  by_cases h : z.1 = w.1
  · right
    intro he
    apply hne
    apply Prod.ext h
    rw [h] at he
    exact sub_left_injective he
  · exact Or.inl h

theorem convex_oval {ε : ℝ} (hε : |ε| < 1 / 2) : Convex ℝ (oval ε) :=
  (strictConvex_oval hε).convex

/-- The two horizontal extremizers force the first component of any
center to vanish. The vertical diameter then forces the second to vanish. -/
theorem not_centrally_symmetric {ε : ℝ} (hne : ε ≠ 0) :
    ¬ ∃ c : ℝ × ℝ, ∀ z ∈ oval ε, c + c - z ∈ oval ε := by
  rintro ⟨⟨x, y⟩, hc⟩
  have hr := hc (1, ε) (by simp [oval])
  have hl := hc (-1, ε) (by simp [oval])
  have hx : x = 0 := by
    have hr' := abs_le.mp (abs_fst_le hr)
    have hl' := abs_le.mp (abs_fst_le hl)
    simp only [Prod.fst_sub, Prod.fst_add] at hr' hl'
    linarith
  subst x
  have ht := hc (0, 1) (by simp [oval])
  have hb := hc (0, -1) (by simp [oval])
  have hy : y = 0 := by
    have ht' := abs_le.mp (abs_unsheared_le ht)
    have hb' := abs_le.mp (abs_unsheared_le hb)
    simp only [Prod.fst_sub, Prod.fst_add, Prod.snd_sub, Prod.snd_add, zero_add, sub_zero,
      zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at ht' hb'
    linarith
  subst y
  change (0 + 0 - 1 : ℝ) ^ 2 + (0 + 0 - ε - ε * (0 + 0 - 1) ^ 2) ^ 2 ≤ 1 at hr
  linarith only [hr, sq_pos_of_ne_zero hne]

/-- No affine image of the closed Euclidean unit disk is this oval.
The affine map may even be singular. -/
theorem not_affine_disk {ε : ℝ} (hne : ε ≠ 0) (F : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ)) :
    oval ε ≠ F '' {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ 1} := by
  intro he
  apply not_centrally_symmetric hne
  refine ⟨F 0, ?_⟩
  rw [he]
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨-z, ?_, ?_⟩
  · change (-z.1) ^ 2 + (-z.2) ^ 2 ≤ 1
    rw [neg_sq, neg_sq]
    exact hz
  · have hf (v : ℝ × ℝ) : F v = F.linear v + F 0 := by
      simpa only [vadd_eq_add, add_zero] using F.map_vadd 0 v
    rw [hf (-z), map_neg, hf z]
    abel

#print axioms isCompact_oval
#print axioms zero_mem_interior
#print axioms strictConvex_oval
#print axioms convex_oval
#print axioms not_centrally_symmetric
#print axioms not_affine_disk

end Wigner.Shear
