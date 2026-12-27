module
public import PolarShape
public import HermiteOrthonormal
public import EndpointCurve

@[expose] public section

noncomputable section
namespace Wigner.Strip.Endpoint
open Real MeasureTheory Filter Set Wigner.Fock
open scoped ComplexConjugate

def trial (h : ℝ) (k : ℕ) (x y : ℝ) (t : ℝ) :=
  (x:ℂ) * hermite h 0 t + (y:ℂ) * hermite h k t

theorem wigner_swap (h : ℝ) (f g : ℝ → ℂ) (q p : ℝ) :
    wigner h g f q p = conj (wigner h f g q p) := by
  unfold wigner
  rw [map_mul, map_inv₀, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
    map_ofNat, ← integral_conj, ← integral_neg_eq_self
      (fun y : ℝ => Wigner.Fock.oscillation h p y * g (q + y/2) * conj (f (q - y/2))) volume]
  apply congrArg (fun z : ℂ => (2 * (π:ℂ) * h)⁻¹ * z)
  apply integral_congr_ae
  filter_upwards with t
  simp only [Wigner.Fock.oscillation, mul_neg, neg_div, sub_neg_eq_add, ← sub_eq_add_neg, map_mul,
    starRingEnd_self_apply, ← Complex.exp_conj, map_neg, Complex.conj_ofReal, Complex.conj_I]
  simp only [Complex.ofReal_neg, neg_neg, neg_mul]
  ring

private theorem four (A B C D : ℝ → ℂ)
    (ha : Integrable A) (hb : Integrable B) (hc : Integrable C) (hd : Integrable D)
    (x y : ℂ) :
    (∫ t, x^2*A t + (x*y)*B t + (x*y)*C t + y^2*D t) =
    x^2*(∫ t, A t) + (x*y)*(∫ t, B t) + (x*y)*(∫ t, C t) + y^2*(∫ t, D t) := by
  have H1 : Integrable (fun t => x^2*A t + (x*y)*B t) :=
    (ha.const_mul (x^2)).add (hb.const_mul (x*y))
  have H2 : Integrable (fun t => x^2*A t + (x*y)*B t + (x*y)*C t) :=
    H1.add (hc.const_mul (x*y))
  rw [integral_add H2 (hd.const_mul (y^2)), integral_add H1 (hc.const_mul (x*y)),
    integral_add (ha.const_mul (x^2)) (hb.const_mul (x*y))]
  simp only [integral_const_mul]

theorem trial_mass {h : ℝ} (hh : 0 < h) {k : ℕ} (hk : 1 ≤ k) (x y : ℝ) :
    (∫ t, ‖trial h k x y t‖^2) = x^2+y^2 := by
  let A := fun n m (t : ℝ) => hermite h n t * conj (hermite h m t)
  have hi (n m) : Integrable (A n m) := by
    simp only [A, hermite_real]
    exact (hermite_memLp hh n).integrable_mul (hermite_memLp hh m)
  have he := four (A 0 0) (A 0 k) (A k 0) (A k k) (hi _ _) (hi _ _) (hi _ _) (hi _ _) x y
  have hk0 : k ≠ 0 := by omega
  have hp (t : ℝ) :
      ((‖trial h k x y t‖ ^ 2 : ℝ):ℂ) = (x:ℂ)^2*A 0 0 t + ((x:ℂ)*y)*A 0 k t +
        ((x:ℂ)*y)*A k 0 t + (y:ℂ)^2*A k k t := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    simp only [trial, A, map_add, map_mul, Complex.conj_ofReal]
    ring
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp only [hp]
  rw [he]
  simp [A, hermite_orthonormal hh, hk0, Ne.symm hk0]

theorem trial_wigner {k : ℕ} (hk : 1 ≤ k) (x y : ℝ) (z : ℂ) :
    (wigner (k:ℝ)⁻¹ (trial (k:ℝ)⁻¹ k x y) (trial (k:ℝ)⁻¹ k x y) z.re z.im).re =
      x^2 * entry k 0 0 z + (2*x*y) * entry k 0 k z + y^2 * entry k k k z := by
  let h := (k:ℝ)⁻¹
  have hh : 0 < h := inv_pos.mpr (by exact_mod_cast hk)
  let A := fun n m (t : ℝ) => Wigner.Fock.oscillation h z.im t *
      hermite h n (z.re+t/2) * conj (hermite h m (z.re-t/2))
  have hi (n m) : Integrable (A n m) := wigner_integrable hh _ _ _ _
  have he := four (A 0 0) (A 0 k) (A k 0) (A k k) (hi _ _) (hi _ _) (hi _ _) (hi _ _) x y
  have hf : wigner h (trial h k x y) (trial h k x y) z.re z.im =
      (x:ℂ)^2 * physicalEntry h 0 0 z + ((x:ℂ)*y) * physicalEntry h 0 k z +
      ((x:ℂ)*y) * physicalEntry h k 0 z + (y:ℂ)^2 * physicalEntry h k k z := by
    unfold physicalEntry wigner
    have hp (t : ℝ) : Wigner.Fock.oscillation h z.im t *
        trial h k x y (z.re+t/2) * conj (trial h k x y (z.re-t/2)) =
        (x:ℂ)^2*A 0 0 t + ((x:ℂ)*y)*A 0 k t + ((x:ℂ)*y)*A k 0 t + (y:ℂ)^2*A k k t := by
      simp only [trial, A, map_add, map_mul, Complex.conj_ofReal]
      ring
    simp only [hp]
    rw [he]
    unfold A
    ring
  have hg : physicalEntry h k 0 z = conj (physicalEntry h 0 k z) := wigner_swap _ _ _ _ _
  change (wigner h _ _ _ _).re = _
  rw [hf, hg]
  unfold entry
  simp only [h, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.add_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.conj_re]
  ring

theorem trial_integral {k : ℕ} (hk : 1 ≤ k) (hK : IsCompact (shape k)) (x y : ℝ) :
    (∫ z in shape k, (wigner (k:ℝ)⁻¹ (trial (k:ℝ)⁻¹ k x y)
      (trial (k:ℝ)⁻¹ k x y) z.re z.im).re) =
    x^2*(∫ z in shape k, entry k 0 0 z) + 2*x*y*(∫ z in shape k, entry k 0 k z) +
      y^2*(∫ z in shape k, entry k k k z) := by
  have hi (c : ℝ) (n m : ℕ) :
      IntegrableOn (fun z => c * entry k n m z) (shape k) :=
    ((continuous_const.mul (entry_cont hk n m)).continuousOn.integrableOn_compact hK)
  have H : IntegrableOn (fun z => x^2 * entry k 0 0 z + 2*x*y*entry k 0 k z) (shape k) :=
    (hi (x^2) 0 0).add (hi (2*x*y) 0 k)
  simp only [trial_wigner hk]
  rw [integral_add H (hi (y^2) k k), integral_add (hi (x^2) 0 0) (hi (2*x*y) 0 k)]
  simp only [integral_const_mul]

/-- Physical violation at every sufficiently large frequency. -/
theorem violation :
    ∀ᶠ k : ℕ in atTop, ∃ f : ℝ → ℂ, MemLp f 2 ∧
      0 < (∫ t, ‖f t‖^2) ∧
      (∫ t, ‖f t‖^2) < ∫ z in shape k, (wigner (k:ℝ)⁻¹ f f z.re z.im).re := by
  filter_upwards [eventually_ge_atTop 1, compact_radius, actual_minor] with k hk hc he
  obtain ⟨x,y,hpos,hlt⟩ := he
  have hh : 0 < (k:ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hk)
  refine ⟨trial (k:ℝ)⁻¹ k x y,
    ((hermite_memLp hh 0).const_mul (x:ℂ)).add ((hermite_memLp hh k).const_mul (y:ℂ)), ?_⟩
  rw [trial_mass hh hk, trial_integral hk hc]
  exact ⟨hpos, hlt⟩

/-- At the critical strip width the profiles converge uniformly to the disk.
Their real boundaries are regular analytic curves with positive signed curvature
and their physical Wigner integrals strictly exceed the squared state norm. -/
theorem strip_endpoint :
    TendstoUniformlyOn radiusExt (fun _ => 1) atTop {z : ℂ | |z.im| ≤ log 2/2} ∧
    ∀ᶠ k : ℕ in atTop,
      Differentiable ℂ (radiusExt k) ∧ Function.Periodic (radiusExt k) (2*(π:ℂ)) ∧
      (∀ t : ℝ, radiusExt k t = (radius k t : ℂ)) ∧
      Convex ℝ (shape k) ∧ IsCompact (shape k) ∧ Metric.closedBall (0:ℂ) (7/8) ⊆ shape k ∧
      frontier (shape k) = Set.range (boundaryCurve k) ∧
      (∀ t : ℝ, let X := fun x => (boundaryCurve k x).re
                let Y := fun x => (boundaryCurve k x).im
                AnalyticAt ℝ X t ∧ AnalyticAt ℝ Y t ∧
                0 < (deriv X t)^2 + (deriv Y t)^2 ∧
                0 < deriv X t * deriv (deriv Y) t - deriv Y t * deriv (deriv X) t) ∧
      ∃ f : ℝ → ℂ, MemLp f 2 ∧
        0 < (∫ t, ‖f t‖^2) ∧
        (∫ t, ‖f t‖^2) < ∫ z in shape k, (wigner (k:ℝ)⁻¹ f f z.re z.im).re := by
  refine ⟨radiusExt_uniform, ?_⟩
  filter_upwards [convex_radius, compact_radius, ball_radius, boundary_frontier,
    regular_positive_curve, violation] with k hv hc hb hf hr hw
  exact ⟨radiusExt_entire k, radiusExt_periodic k, radiusExt_real k, hv, hc, hb, hf,
    fun t => ⟨(boundaryCurve_analytic k t).1, (boundaryCurve_analytic k t).2, hr t⟩, hw⟩

/-- Even k suffice on every narrower strip, with arbitrary frequency floor. -/
theorem symmetric_examples {s ε : ℝ} (hs : s ≤ log 2 / 2) (he : 0 < ε) (N : ℕ) :
    ∃ k : ℕ, N ≤ k ∧ 1 ≤ k ∧ Even k ∧
      (∀ z : ℂ, |z.im| ≤ s → ‖radiusExt k z - 1‖ < ε) ∧
      (∀ z : ℂ, -z ∈ shape k ↔ z ∈ shape k) ∧
      (∀ t : ℝ, 0 < radius k t ∧ 0 < polarCurvature k t) ∧
      Convex ℝ (shape k) ∧ IsCompact (shape k) ∧
      ∃ f : ℝ → ℂ, MemLp f 2 ∧
        0 < (∫ t, ‖f t‖^2) ∧
        (∫ t, ‖f t‖^2) < ∫ z in shape k, (wigner (k:ℝ)⁻¹ f f z.re z.im).re := by
  have ht := Metric.tendstoUniformlyOn_iff.mp radiusExt_uniform ε he
  have hall := ht.and (positive_curvature.and (convex_radius.and (compact_radius.and violation)))
  obtain ⟨n, hn⟩ := eventually_atTop.1 hall
  let j := n + N + 1
  have hj := hn (j+j) (by unfold j; omega)
  refine ⟨j+j, by unfold j; omega, by unfold j; omega, ⟨j,rfl⟩, ?_,
    even_symmetry ⟨j,rfl⟩, hj.2⟩
  intro z hz
  rw [← dist_eq_norm, dist_comm]
  exact hj.1 z (hz.trans hs)

#print axioms trial_mass
#print axioms trial_wigner
#print axioms trial_integral
#print axioms violation
#print axioms strip_endpoint
#print axioms symmetric_examples
end Wigner.Strip.Endpoint

