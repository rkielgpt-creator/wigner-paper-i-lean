module
public import Mathlib.Analysis.Complex.SqrtDeriv
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Circular projection roots in a fixed annulus

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team, following the planar
chapter team's argument in `research/manuscript/planar/strip.tex`
(`bp:continuation`) at 917b7d15a144a88635255775a3778744661b182d.
Factoring the quadratic at a nearby real abscissa controls both roots
uniformly, including the two double roots.
-/

open Set Metric
open scoped ComplexConjugate
noncomputable section
namespace Wigner.Strip.Chord

/-- At a real abscissa in the segment, both roots have unit norm. -/
private lemma disk_real_pair {y : ℝ} (hy : y ∈ Icc (-1) 1) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ w * conj w = 1 ∧ w + conj w = 2 * y := by
  let w := (y : ℂ) + (Real.sqrt (1 - y ^ 2) : ℂ) * Complex.I
  have hy' : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hn : Complex.normSq w = 1 := by
    simp [w, Complex.normSq_apply, ← sq, Real.sq_sqrt hy']
  refine ⟨w, ?_, ?_, ?_⟩
  · rw [Complex.norm_def, hn, Real.sqrt_one]
  · rw [Complex.mul_conj, hn, Complex.ofReal_one]
  · rw [Complex.add_conj]
    simp [w]

/-- Comparing with a real abscissa excludes an entire smaller disk. -/
private lemma disk_root_lower {x u v : ℂ} {y s : ℝ} (hs : s < 1)
    (hy : y ∈ Icc (-1) 1) (hx : ‖x - y‖ < (1 - s) ^ 2 / 2)
    (hp : u * v = 1) (ha : u + v = 2 * x) :
    s < ‖u‖ := by
  obtain ⟨w, hw, hprod, hsum⟩ := disk_real_pair hy
  have he : (w - u) * (conj w - u) = 2 * (x - y) * u := by
    calc
      _ = w * conj w - (w + conj w) * u + u ^ 2 := by ring
      _ = u * v - 2 * y * u + u ^ 2 := by rw [hprod, hsum, hp]
      _ = _ := by rw [mul_sub, ← ha]; ring
  by_contra! hu
  have h₁ : 1 - s ≤ ‖w - u‖ := by
    have h := norm_sub_norm_le w u
    rw [hw] at h
    linarith
  have h₂ : 1 - s ≤ ‖conj w - u‖ := by
    have h := norm_sub_norm_le (conj w) u
    rw [Complex.norm_conj, hw] at h
    linarith
  have hbound := mul_le_mul h₁ h₂ (sub_nonneg.mpr hs.le) (norm_nonneg _)
  rw [← sq, ← norm_mul, he, norm_mul, norm_mul,
    show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num] at hbound
  have hsmall := mul_le_of_le_one_right (by positivity : 0 ≤ 2 * ‖x - y‖) (hu.trans hs.le)
  linarith

/-- For the circular projection the two roots, counted with multiplicity,
stay strictly inside the given annulus throughout a uniform thickening
of the closed segment. -/
theorem disk_roots {r R : ℝ} (hr : 0 < r) (hr' : r < 1) (hR : 1 < R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ thickening δ (Complex.ofReal '' Icc (-1) 1),
      ∃ u v : ℂ, u * v = 1 ∧ u + v = 2 * x ∧
        r < ‖u‖ ∧ ‖u‖ < R ∧ r < ‖v‖ ∧ ‖v‖ < R := by
  let s := max r (1 / R)
  have hs : s < 1 := max_lt hr' (by rw [one_div]; exact inv_lt_one_of_one_lt₀ hR)
  have hs' : 0 < 1 - s := sub_pos.mpr hs
  refine ⟨(1 - s) ^ 2 / 2, by positivity, ?_⟩
  intro x hx
  obtain ⟨_, ⟨y, hy, rfl⟩, hxy⟩ := mem_thickening_iff.mp hx
  rw [dist_eq_norm] at hxy
  let z := Complex.sqrt (x ^ 2 - 1)
  have hz : z ^ 2 = x ^ 2 - 1 := by
    rw [show z = Complex.sqrt (x ^ 2 - 1) from rfl, Complex.sqrt, ← Complex.cpow_mul_nat]
    norm_num
  let u := x + z
  let v := x - z
  have hp : u * v = 1 := by unfold u v; rw [← sq_sub_sq, hz]; ring
  have ha : u + v = 2 * x := by unfold u v; ring
  have hpn : ‖u‖ * ‖v‖ = 1 := by rw [← norm_mul, hp, norm_one]
  have hlow := disk_root_lower hs hy hxy hp ha
  have hhigh := disk_root_lower hs hy hxy ((mul_comm v u).trans hp) ((add_comm v u).trans ha)
  have hupper (a b : ℝ) (hab : a * b = 1) (hb : s < b) : a < R := by
    have hb₀ : 0 < b := hr.trans ((le_max_left _ _).trans_lt hb)
    have h := (div_lt_iff₀ (zero_lt_one.trans hR)).mp ((le_max_right _ _).trans_lt hb)
    exact lt_of_mul_lt_mul_right (hab.trans_lt (h.trans_eq (mul_comm b R))) hb₀.le
  exact ⟨u, v, hp, ha, (le_max_left _ _).trans_lt hlow, hupper _ _ hpn hhigh,
    (le_max_left _ _).trans_lt hhigh, hupper _ _ ((mul_comm _ _).trans hpn) hlow⟩

#print axioms disk_roots

end Wigner.Strip.Chord
