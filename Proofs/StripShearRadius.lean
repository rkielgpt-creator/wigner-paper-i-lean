module
public import PositiveStrip
public import ShearBoundary
public import Mathlib.Analysis.Calculus.ImplicitContDiff

@[expose] public section

/-!
# Holomorphic polar radius of the sheared disk

Account 5 for Ryan Kielhorn. Adaptation of the bounded planar team's
strip.tex, Corollary bp:shear. Apply the implicit function theorem once
at the disk in the two complex coefficients of the radial equation.
This gives a uniform neighborhood for the whole angular strip.
The geometric input for the actual mask is the Lean team's ShearBoundary.
-/
noncomputable section
namespace Wigner.Strip.Shear
open Set Filter Metric Topology Real Wigner.Strip.Chord
open scoped ComplexConjugate

private def equation (p : (ℂ × ℂ) × ℂ) : ℂ :=
  p.2 ^ 2 - 1 - 2 * p.1.1 * p.2 ^ 3 + p.1.2 ^ 2 * p.2 ^ 4

private theorem branch {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℂ × ℂ → ℂ, ∃ r : ℝ, 0 < r ∧
      ∀ p : ℂ × ℂ, ‖p‖ < r →
        DifferentiableAt ℂ R p ∧ equation (p, R p) = 0 ∧ ‖R p - 1‖ < ε ∧
        (conj p.1 = p.1 → conj p.2 = p.2 → (R p).im = 0) := by
  let q : (ℂ × ℂ) × ℂ := (0, 1)
  have hf : ContDiffAt ℂ 1 equation q := by unfold equation; fun_prop
  have hn : (1 : WithTop ℕ∞) ≠ 0 := one_ne_zero
  have hf' : HasFDerivAt (fun z => equation (0, z))
      (fderiv ℂ equation q ∘L .inr ℂ (ℂ × ℂ) ℂ) 1 :=
    (hf.differentiableAt hn).hasFDerivAt.comp 1 (hasFDerivAt_prodMk_right 0 1)
  have hd : HasDerivAt (fun z => equation (0, z)) 2 1 := by
    simpa [equation] using (((hasDerivAt_id' (1 : ℂ)).pow 2).sub_const 1)
  have hi : (fderiv ℂ equation q ∘L .inr ℂ (ℂ × ℂ) ℂ).IsInvertible :=
    ⟨_, (hd.hasFDerivAt_equiv two_ne_zero).unique hf'⟩
  let R := hf.implicitFunction hn hi
  have hR : ContDiffAt ℂ 1 R 0 := hf.contDiffAt_implicitFunction hn hi
  have hR0 : R 0 = 1 := hf.implicitFunction_apply_self hn hi
  have hz : equation q = 0 := by simp [equation, q]
  have hc : Tendsto (fun p => conj (R p)) (𝓝 0) (𝓝 1) := by
    simpa only [hR0, map_one] using hR.continuousAt.conj.tendsto
  have he : ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), ‖R p - 1‖ < ε := by
    exact (hR.continuousAt.sub continuousAt_const).norm.eventually
      (gt_mem_nhds (by simpa [hR0] using hε))
  refine ⟨R, ?_⟩
  suffices ∀ᶠ p in 𝓝 (0 : ℂ × ℂ),
      DifferentiableAt ℂ R p ∧ equation (p, R p) = 0 ∧ ‖R p - 1‖ < ε ∧
      (conj p.1 = p.1 → conj p.2 = p.2 → (R p).im = 0) by
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp this
    exact ⟨r, hr, fun p hp => h (by simpa using hp)⟩
  have hu := (tendsto_id.prodMk_nhds hc).eventually
    (hf.eventually_apply_eq_iff_implicitFunction hn hi)
  filter_upwards [hR.eventually (by simp), hf.eventually_apply_implicitFunction hn hi,
    he, hu] with p hp hroot hclose heq
  have hzero : equation (p, R p) = 0 := hroot.trans hz
  refine ⟨hp.differentiableAt hn, hzero, hclose, ?_⟩
  intro ha hb
  apply Complex.conj_eq_iff_im.mp
  symm
  apply heq.mp
  rw [hz]
  simpa [equation, ha, hb, map_ofNat] using congrArg (conj : ℂ → ℂ) hzero

private theorem strip_trig {s : ℝ} {z : ℂ} (hz : |z.im| < s) :
    ‖Complex.cos z‖ ≤ exp s ∧ ‖Complex.sin z‖ ≤ exp s := by
  have h₁ : ‖Complex.exp (z * Complex.I)‖ ≤ exp s := by
    rw [Complex.norm_exp, Complex.mul_I_re, Real.exp_le_exp]
    linarith [(abs_lt.mp hz).1]
  have h₂ : ‖Complex.exp (-z * Complex.I)‖ ≤ exp s := by
    rw [Complex.norm_exp, Complex.mul_I_re, Complex.neg_im, neg_neg, Real.exp_le_exp]
    exact (abs_lt.mp hz).2.le
  constructor
  · rw [Complex.cos, norm_div, Complex.norm_ofNat]
    linarith [norm_add_le (Complex.exp (z * Complex.I)) (Complex.exp (-z * Complex.I))]
  · rw [Complex.sin, norm_div, Complex.norm_ofNat, norm_mul, Complex.norm_I]
    linarith [norm_sub_le (Complex.exp (-z * Complex.I)) (Complex.exp (z * Complex.I))]

private def coeff (δ : ℝ) (z : ℂ) : ℂ × ℂ :=
  (δ * Complex.cos z ^ 2 * Complex.sin z, δ * Complex.cos z ^ 2)

private theorem coeff_bound {s δ : ℝ} (hs : 0 < s) {z : ℂ} (hz : |z.im| < s) :
    ‖coeff δ z‖ ≤ |δ| * exp s ^ 3 := by
  obtain ⟨hc, hn⟩ := strip_trig hz
  have ha := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hc 2) (abs_nonneg δ)
  simp only [coeff, Prod.norm_def, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
  rw [pow_succ (exp s) 2, ← mul_assoc |δ| (exp s ^ 2)]
  exact max_le (mul_le_mul ha hn (norm_nonneg _) (by positivity))
    (ha.trans (le_mul_of_one_le_right (by positivity) (one_le_exp hs.le)))

/-- The exact compact mask in complex plane coordinates. -/
def shearMask (δ : ℝ) : Set ℂ :=
  {z | z.re ^ 2 + (z.im - δ * z.re ^ 2) ^ 2 ≤ 1}

private theorem on_boundary {δ : ℝ} {f : ℂ → ℂ} {t : ℝ}
    (hre : (f t).im = 0) (he : equation (coeff δ t, f t) = 0) :
    ((polarPoint f t).re, (polarPoint f t).im) ∈ frontier (Wigner.Shear.oval δ) := by
  have hreal : ((f t).re : ℂ) = f t := by
    exact Complex.ext rfl (by simpa using hre.symm)
  have hpoly : (f t).re ^ 2 - 1 - 2 * (δ * cos t ^ 2 * sin t) * (f t).re ^ 3 +
      (δ * cos t ^ 2) ^ 2 * (f t).re ^ 4 = 0 := by
    apply Complex.ofReal_injective
    push_cast
    simpa [equation, coeff, hreal] using he
  rw [Wigner.Shear.frontier_iff]
  simp only [polarPoint, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, circleMap_zero_re, circleMap_zero_im, one_mul, zero_mul,
    add_zero, sub_zero]
  linear_combination hpoly + ((f t).re ^ 2) * Real.cos_sq_add_sin_sq t

/-- A radial parametrization with positive radius on the frontier of the
closed shear fills exactly its sublevel set. -/
private theorem fill {δ : ℝ} (hδ : |δ| < 1/2) {f : ℂ → ℂ}
    (hr : ∀ t : ℝ, 0 < (f t).re)
    (hb : ∀ t : ℝ, ((polarPoint f t).re, (polarPoint f t).im) ∈
      frontier (Wigner.Shear.oval δ)) :
    radialBody f = shearMask δ := by
  let xy : ℂ → ℝ × ℝ := fun z => (z.re, z.im)
  have hxy (t : ℝ) (w : ℂ) : xy (↑t * w) = t • xy w := by
    ext <;> simp [xy]
  have hc := Wigner.Shear.convex_oval hδ
  have hi := Wigner.Shear.zero_mem_interior δ
  ext z
  change z ∈ radialBody f ↔ xy z ∈ Wigner.Shear.oval δ
  constructor
  · rintro ⟨t, u, hu, rfl⟩
    rw [hxy]
    have hp := (Wigner.Shear.isCompact_oval δ).isClosed.frontier_subset (hb t)
    simpa only [smul_zero, zero_add, xy] using
      hc (interior_subset hi) hp (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)
  intro hz
  have harg : (‖z‖ : ℂ) * circleMap 0 1 z.arg = z := by
    rw [circleMap_zero, Complex.ofReal_one, one_mul, Complex.norm_mul_exp_arg_mul_I]
  have hpos := hr z.arg
  have hle : ‖z‖ ≤ (f z.arg).re := by
    by_contra! h
    have hn := hpos.trans h
    have ht : (f z.arg).re / ‖z‖ < 1 := (div_lt_one hn).mpr h
    have heq : polarPoint f z.arg = (((f z.arg).re / ‖z‖ : ℝ) : ℂ) * z := by
      calc
        _ = (((f z.arg).re / ‖z‖ : ℝ) : ℂ) * ((‖z‖ : ℂ) * circleMap 0 1 z.arg) := by
          rw [← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ hn.ne']
          rfl
        _ = _ := by rw [harg]
    apply (hb z.arg).2
    change xy (polarPoint f z.arg) ∈ interior (Wigner.Shear.oval δ)
    rw [heq, hxy]
    simpa only [smul_zero, zero_add] using
      hc.combo_interior_self_mem_interior hi hz (sub_pos.mpr ht)
        (div_nonneg hpos.le hn.le) (sub_add_cancel 1 _)
  refine ⟨z.arg, ‖z‖ / (f z.arg).re,
    ⟨div_nonneg (norm_nonneg _) hpos.le, (div_le_one hpos).mpr hle⟩, ?_⟩
  rw [polarPoint, ← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ hpos.ne', harg]

/-- At every fixed positive strip width the genuine sheared disk has
a holomorphic periodic radius tending uniformly to one as δ tends to zero. -/
theorem shear_radius {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ δ : ℝ, |δ| < η →
      ∃ f : ℂ → ℂ, Function.Periodic f (2 * π) ∧
        DifferentiableOn ℂ f {z : ℂ | |z.im| < s} ∧
        (∀ t : ℝ, (f t).im = 0 ∧ 0 < (f t).re) ∧
        (∀ z : ℂ, |z.im| < s → ‖f z - 1‖ ≤ ε) ∧
        radialBody f = shearMask δ := by
  obtain ⟨R, r, hr, hR⟩ := branch (lt_min hε zero_lt_one)
  refine ⟨min (1/2) (r / exp s ^ 3), by positivity, ?_⟩
  intro δ hδ
  obtain ⟨hsm, hlt⟩ := lt_min_iff.mp hδ
  have hu (z : ℂ) (hz : |z.im| < s) :=
    hR (coeff δ z) ((coeff_bound (δ := δ) hs hz).trans_lt
      ((lt_div_iff₀ (by positivity : 0 < exp s ^ 3)).mp hlt))
  let f := R ∘ coeff δ
  have ht (t : ℝ) : |(t : ℂ).im| < s := by simpa using hs
  have hre (t : ℝ) : (f t).im = 0 := by
    apply (hu t (ht t)).2.2.2
    · simp [coeff, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    · simp [coeff, ← Complex.ofReal_cos]
  have hpos (t : ℝ) : 0 < (f t).re := by
    have hh : |(f t - 1).re| < 1 := (Complex.abs_re_le_norm _).trans_lt
      (lt_min_iff.mp (hu t (ht t)).2.2.1).2
    rw [Complex.sub_re, Complex.one_re, abs_lt] at hh
    linarith
  refine ⟨f, ?_, ?_, fun t => ⟨hre t, hpos t⟩,
    fun z hz => (lt_min_iff.mp (hu z hz).2.2.1).1.le, fill hsm hpos ?_⟩
  · intro z
    simp [f, coeff, Complex.cos_add_two_pi, Complex.sin_add_two_pi]
  · intro z hz
    apply DifferentiableAt.differentiableWithinAt
    exact (hu z hz).1.comp z (by unfold coeff; fun_prop)
  · exact fun t => on_boundary (hre t) (hu t (ht t)).2.1

#print axioms shear_radius
end Wigner.Strip.Shear
