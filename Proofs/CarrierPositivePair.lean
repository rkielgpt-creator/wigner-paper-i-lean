module
public import CarrierPick

@[expose] public section

/-! # A positive complex pair for the rescaled entire limit, Paper I §3 -/
noncomputable section
namespace Wigner.NegativeCorrection
open Filter Set Complex
open scoped Topology ComplexConjugate

def complexCarrierRate (g : ℂ → ℂ) (x : ℝ) (z w : ℂ) : ℝ :=
  ((z + conj w) * g ((x : ℂ) + I * (z - conj w) / 2)).re -
    z.re * (g (↑(x - z.im) : ℂ)).re - w.re * (g (↑(x - w.im) : ℂ)).re

theorem exists_positive_complex_pair {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hr : ∀ t : ℝ, (g t).im = 0) (hn : ∀ t : ℝ, 0 ≤ (g t).re)
    (hm : Monotone fun t : ℝ => (g t).re) (hd : g 0 ≠ g 1) :
    ∃ (x : ℝ) (z w : ℂ), 0 < z.re ∧ 0 < w.re ∧ 0 < complexCarrierRate g x z w := by
  obtain ⟨q,hq,hi⟩ := exists_lower_image_of_nonneg hg hr hn hd
  let x := q.re
  let y := q.im
  let f := fun t : ℝ => (g t).re
  obtain ⟨r,hr'⟩ := exists_gt (max 0 (y * (f x - (g q).re) / (-(g q).im)))
  have rpos : 0 < r := lt_of_le_of_lt (le_max_left _ _) hr'
  have hy : 0 < y := hq
  have hgap : y * (f x - (g q).re) < r * (-(g q).im) :=
    (div_lt_iff₀ (neg_pos.mpr hi)).mp ((le_max_right _ _).trans_lt hr')
  have hle : f (x-r) ≤ f x := hm (sub_le_self x rpos.le)
  let d (t : ℝ) := (2*t) * (g q).re - (2*r) * (g q).im -
      (t+y) * f (x-r) - (t-y) * f (x+r)
  have hd0 : 0 < d y := by
    unfold d
    linarith [mul_le_mul_of_nonneg_left hle hy.le]
  have hdcont : Continuous d := by unfold d; fun_prop
  obtain ⟨t,ht,hpos⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] y, y < t from self_mem_nhdsWithin).and
    ((hdcont.continuousWithinAt (x := y) (s := Ioi y)).tendsto.eventually_const_lt hd0)).exists
  change y < t at ht
  let z : ℂ := ↑(t+y) + ↑r*I
  let w : ℂ := ↑(t-y) - ↑r*I
  have hz : z.re = t+y := by simp [z]
  have hw : w.re = t-y := by simp [w]
  have hzi : z.im = r := by simp [z]
  have hwi : w.im = -r := by simp [w]
  have hq' : (x : ℂ) + I * (z - conj w) / 2 = q := by
    apply Complex.ext <;> simp [z,w,x,y]
  refine ⟨x,z,w,by rw [hz]; linarith, by rw [hw]; linarith, ?_⟩
  unfold complexCarrierRate
  rw [hq', mul_re, add_re, add_im, conj_re, conj_im, hz, hw, hzi, hwi, sub_neg_eq_add]
  unfold d f at hpos
  linarith

#print axioms exists_positive_complex_pair
end Wigner.NegativeCorrection
