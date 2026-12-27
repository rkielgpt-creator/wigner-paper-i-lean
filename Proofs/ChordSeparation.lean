module
public import ChordDiskRoots
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A common neighborhood separated from the two projected circles

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team, following the planar
chapter team's argument in `research/manuscript/planar/strip.tex`
(`bp:continuation`) at 917b7d15a144a88635255775a3778744661b182d.
-/

open Set Metric
noncomputable section
namespace Wigner.Strip.Chord

/-- Circular projection in the complex annulus coordinate. -/
def diskX (w : ℂ) : ℂ := (w + w⁻¹) / 2

/-- Clearing the denominator of the projection equation gives exactly
the monic quadratic, also when the two roots coincide. -/
lemma diskX_factorization {w x u v : ℂ} (hw : w ≠ 0)
    (hp : u * v = 1) (ha : u + v = 2 * x) :
    (w - u) * (w - v) = 2 * w * (diskX w - x) := by
  calc
    _ = w ^ 2 - (u + v) * w + u * v := by ring
    _ = _ := by rw [hp, ha, diskX]; field_simp; ring

/-- Restrict the abscissas to half the thickening in `disk_roots`.
The remaining half separates the closure from both projected circles. -/
theorem disk_separation {r R : ℝ} (hr : 0 < r) (hr' : r < 1) (hR : 1 < R) :
    ∃ (V : Set ℂ) (δ : ℝ), IsOpen V ∧ Bornology.IsBounded V ∧
      Complex.ofReal '' Icc (-1) 1 ⊆ V ∧ 0 < δ ∧
      (∀ x ∈ closure V, ∃ u v : ℂ, u * v = 1 ∧ u + v = 2 * x ∧
        r < ‖u‖ ∧ ‖u‖ < R ∧ r < ‖v‖ ∧ ‖v‖ < R) ∧
      ∀ x ∈ closure V, ∀ w ∈ sphere 0 r ∪ sphere 0 R, 2 * δ ≤ ‖diskX w - x‖ := by
  obtain ⟨d, hd, roots⟩ := disk_roots hr hr' hR
  let S := Complex.ofReal '' Icc (-1) 1
  have hS : IsCompact S := isCompact_Icc.image Complex.continuous_ofReal
  have hs := closure_thickening_subset_cthickening (d / 2) S
  refine ⟨thickening (d / 2) S, d / 4, isOpen_thickening, hS.isBounded.thickening,
    self_subset_thickening (by positivity) S, by positivity, ?_, ?_⟩
  · exact fun x hx => roots x (cthickening_subset_thickening' hd (half_lt_self hd) S (hs hx))
  intro x hx w hw
  simp only [mem_union, mem_sphere, dist_zero_right] at hw
  have hw₀ : w ≠ 0 := norm_pos_iff.mp (by rcases hw with h | h <;> linarith)
  by_contra! hdist
  have hmem : diskX w ∈ thickening (d / 2) (cthickening (d / 2) S) := by
    refine mem_thickening_iff.mpr ⟨x, hs hx, ?_⟩
    rw [dist_eq_norm]
    linarith
  have hmem' := thickening_cthickening_subset (d / 2) (half_pos hd).le S hmem
  rw [add_halves] at hmem'
  obtain ⟨u, v, hp, ha, hru, huR, hrv, hvR⟩ := roots _ hmem'
  have he := diskX_factorization hw₀ hp ha
  rw [sub_self, mul_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero] at he
  rcases he with rfl | rfl <;> rcases hw with h | h <;> linarith

#print axioms disk_separation

end Wigner.Strip.Chord
