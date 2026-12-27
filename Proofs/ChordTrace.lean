module
public import ChordRadial
public import PlaneChart

@[expose] public section

/-!
# Real boundary points on the unit circle

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team, following the bounded
planar team's strip.tex at 5c22cd01, lines 82-91 and 112-115.
-/

open Wigner.Fock
noncomputable section
namespace Wigner.Strip.Chord

/-- The real polar curve in the fixed plane. -/
def polarPoint (f : ℂ → ℂ) (θ : ℝ) : ℂ :=
  ((f θ).re : ℂ) * circleMap 0 1 θ

variable {f : ℂ → ℂ} {s t θ x p : ℝ}

/-- The shift by the direction angle recovers both coordinates in the ray chart. -/
theorem polarPoint_ray_trace (hp : Function.Periodic f (2 * Real.pi))
    (hr : ∀ u : ℝ, (f u).im = 0) (he : polarPoint f θ = ray t x p) :
    polarX f t (circleMap 0 1 (θ - t)) = x ∧
    polarY f t (circleMap 0 1 (θ - t)) = p := by
  let w := circleMap 0 1 (θ - t)
  have hw : ‖w‖ = 1 := by simp [w]
  have hl : polarLift f t w = ((f θ).re : ℂ) := by
    have hz : Complex.exp (↑(θ - t) * Complex.I) = w := by simp [w, circleMap_zero]
    have heq : (t : ℂ) - Complex.I * (↑(θ - t) * Complex.I) = θ := by
      rw [mul_left_comm, Complex.I_mul_I, mul_neg_one, sub_neg_eq_add, Complex.ofReal_sub]
      ring
    rw [polarLift_eq_of_exp_eq hp hz, heq]
    simpa [hr] using (Complex.re_add_im (f θ)).symm
  have hc : ((f θ).re * w.re, (f θ).re * w.im) = (x,p) := by
    apply (planeChart t).injective
    rw [planeChart_apply, planeChart_apply]
    change ray t ((f θ).re * w.re) ((f θ).re * w.im) = ray t x p
    rw [← he, ray, coordinate, Complex.ofReal_mul, Complex.ofReal_mul, mul_assoc,
      ← mul_add, Complex.re_add_im, mul_left_comm]
    simp [w, polarPoint, circleMap_zero_mul]
  have hx : diskX w = w.re := by
    rw [diskX, Complex.inv_eq_conj hw, Complex.add_conj, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    ring
  have hy : diskY w = w.im := by
    rw [diskY, Complex.inv_eq_conj hw, Complex.sub_conj, Complex.ofReal_mul,
      Complex.ofReal_ofNat, div_eq_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
    ring
  change polarX f t w = x ∧ polarY f t w = p
  rw [polarX, polarY, hl, hx, hy, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  exact ⟨congrArg (fun q : ℝ × ℝ => (q.1 : ℂ)) hc,
    congrArg (fun q : ℝ × ℝ => (q.2 : ℂ)) hc⟩

/-- Every real boundary intersection supplies a root with its transverse coordinate. -/
theorem polarPoint_ray (hp : Function.Periodic f (2 * Real.pi))
    (hr : ∀ u : ℝ, (f u).im = 0) (he : polarPoint f θ = ray t x p) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ polarX f t w = x ∧ polarY f t w = p :=
  ⟨circleMap 0 1 (θ - t), by simp, polarPoint_ray_trace hp hr he⟩

/-- The complex coordinate has a real trace along the full circle. -/
theorem polarX_circleMap (hp : Function.Periodic f (2 * Real.pi))
    (hr : ∀ u : ℝ, (f u).im = 0) (t θ : ℝ) :
    polarX f t (circleMap 0 1 (θ - t)) = lineProjection t (polarPoint f θ) := by
  obtain ⟨⟨x,p⟩, he⟩ := (planeChart t).surjective (polarPoint f θ)
  rw [planeChart_apply] at he
  rw [(polarPoint_ray_trace hp hr he.symm).1, ← he, lineProjection_ray]

/-- Fermat's theorem on the real trace forces the complex derivative to vanish,
since the angular parametrization has nonzero velocity. -/
theorem deriv_polarX_eq_zero (hs : 0 < s) (hp : Function.Periodic f (2 * Real.pi))
    (hf : AnalyticOnNhd ℂ f {z | |z.im| < s}) (hr : ∀ u : ℝ, (f u).im = 0)
    (hm : IsLocalExtr (fun u => lineProjection t (polarPoint f u)) θ) :
    deriv (polarX f t) (circleMap 0 1 (θ - t)) = 0 := by
  let w := circleMap 0 1 (θ - t)
  have hw : ‖w‖ = 1 := by simp [w]
  have hn : w ≠ 0 := norm_pos_iff.mp (by rw [hw]; exact one_pos)
  have hz : |((t : ℂ) - Complex.I * Complex.log w).im| < s := by
    simpa [Complex.I_mul_im, Complex.log_re, hw] using hs
  have hX : DifferentiableAt ℂ (polarX f t) w :=
    (hasDerivAt_polarLift hp hf hn hz).differentiableAt.mul
      ((disk_analytic_annulus (R := 1) one_pos).1 w ⟨hw.ge, hw.le⟩).differentiableAt
  let g := fun u => lineProjection t (polarPoint f u)
  have hd : HasDerivAt (fun u => (g u : ℂ))
      (deriv (polarX f t) w * (w * Complex.I)) θ := by
    have hc := (hasDerivAt_circleMap 0 1 (θ - t)).comp_sub_const θ t
    simpa only [Function.comp_def, polarX_circleMap hp hr, g] using hX.hasDerivAt.comp θ hc
  have hg : DifferentiableAt ℝ g θ := by
    simpa only [Function.comp_def, Complex.ofReal_re] using
      (Complex.differentiable_re _).comp θ hd.differentiableAt
  have hzero := hd.unique hg.hasDerivAt.ofReal_comp
  rw [show deriv g θ = 0 from hm.deriv_eq_zero, Complex.ofReal_zero] at hzero
  exact (mul_eq_zero.mp hzero).resolve_right (mul_ne_zero hn Complex.I_ne_zero)

/-- A supporting ray gives a critical root of the annular coordinate. -/
theorem polarPoint_extremum (hs : 0 < s) (hp : Function.Periodic f (2 * Real.pi))
    (hf : AnalyticOnNhd ℂ f {z | |z.im| < s}) (hr : ∀ u : ℝ, (f u).im = 0)
    (he : polarPoint f θ = ray t x p)
    (hm : (∀ u : ℝ, lineProjection t (polarPoint f u) ≤ x) ∨
      (∀ u : ℝ, x ≤ lineProjection t (polarPoint f u))) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ polarX f t w = x ∧ polarY f t w = p ∧
      deriv (polarX f t) w = 0 := by
  obtain ⟨hx,hy⟩ := polarPoint_ray_trace hp hr he
  refine ⟨circleMap 0 1 (θ - t), by simp, hx, hy, deriv_polarX_eq_zero hs hp hf hr ?_⟩
  have hθ : lineProjection t (polarPoint f θ) = x := by rw [he, lineProjection_ray]
  rw [← hθ] at hm
  exact hm.elim (fun h => Or.inr (Filter.Eventually.of_forall h))
    (fun h => Or.inl (Filter.Eventually.of_forall h))

#print axioms polarPoint_ray_trace
#print axioms polarPoint_ray
#print axioms polarX_circleMap
#print axioms deriv_polarX_eq_zero
#print axioms polarPoint_extremum

end Wigner.Strip.Chord
