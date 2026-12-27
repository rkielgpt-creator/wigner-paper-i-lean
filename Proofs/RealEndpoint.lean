module
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import EndpointWitness

@[expose] public section

/-! Concrete real Poisson mass and endpoint scale for the angular strip obstruction. -/

noncomputable section
namespace Wigner.Strip.Endpoint
open Filter Topology

def mass (k j : ℕ) : ℝ :=
  Real.exp (-(k:ℝ)) * ((k:ℝ)^j / j.factorial)

theorem mass_total (k : ℕ) : HasSum (mass k) (1:ℝ) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (k : ℝ)).mul_left (Real.exp (-(k:ℝ)))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  exact h

private theorem sum_eq (p : ℕ → ℝ) (N : ℕ) :
    partialSum p N = ∑ i ∈ Finset.range N, p i := by
  induction N with
  | zero => simp [partialSum_zero]
  | succ n ih => rw [partialSum_succ, ih, Finset.sum_range_succ]

def law (k : ℕ) : Poisson ℝ k where
  p := mass k
  nonneg j := by unfold mass; positivity
  step j := by
    change (((j+1:ℕ):ℝ)) * mass k (j+1) = (k:ℝ) * mass k j
    unfold mass
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
    have hj : ((j+1:ℕ):ℝ) ≠ 0 := by positivity
    have hf : (j.factorial:ℝ) ≠ 0 := by positivity
    field_simp
  mass := by
    have a := (mass_total k).tendsto_sum_nat.eventually
      (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))
    obtain ⟨n, hn, h⟩ := ((eventually_ge_atTop (k+1)).and a).exists
    refine ⟨n-1, by omega, ?_⟩
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n), sum_eq]
    change 1/2 < ∑ i ∈ Finset.range n, mass k i at h
    linarith

theorem mode (k : ℕ) (hk : 1 ≤ k) :
    3 ≤ 40 * Real.sqrt k * mass k k := by
  apply (law k).lower_mode
  · exact Real.one_le_sqrt.mpr (by exact_mod_cast hk)
  · exact Real.mul_self_sqrt (by positivity)

def amplitude (k : ℕ) : ℝ := √((√(k:ℝ) * 2^k)⁻¹)

theorem amplitude_pos {k : ℕ} (hk : 1 ≤ k) : 0 < amplitude k := by
  have : (0:ℝ) < k := by exact_mod_cast hk
  unfold amplitude
  positivity

theorem balance (k : ℕ) (hk : 1 ≤ k) :
    √(k:ℝ) * (amplitude k ^ 2 * 2^k) = 1 := by
  have : (0:ℝ) < k := by exact_mod_cast hk
  unfold amplitude
  rw [Real.sq_sqrt (by positivity)]
  field_simp

theorem small : ∀ᶠ k : ℕ in atTop, (k:ℝ) * amplitude k ≤ 1/16 := by
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one 2
    (show (0:ℝ) ≤ 2⁻¹ by norm_num) (by norm_num)
  filter_upwards [eventually_ge_atTop 1, ht.eventually
    (gt_mem_nhds (show (0:ℝ) < (1/16)^2 by norm_num))] with k hk h
  change (k:ℝ)^2 * (2⁻¹ : ℝ)^k < (1/16)^2 at h
  have hs := Real.one_le_sqrt.mpr (show (1:ℝ) ≤ k by exact_mod_cast hk)
  have hd : amplitude k ^ 2 ≤ (2⁻¹:ℝ)^k := by
    unfold amplitude
    rw [Real.sq_sqrt (by positivity), inv_pow, ← one_div, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_left (by positivity) hs)
  have hz := (mul_le_mul_of_nonneg_left hd (sq_nonneg (k:ℝ))).trans h.le
  rw [← mul_pow] at hz
  nlinarith

def weight (k : ℕ) (r : ℝ) := Real.exp (-(k:ℝ) * r^2) * r^(k+1)

private theorem radial {k : ℕ} (hk : 1 ≤ k) (h : (k:ℝ) * amplitude k ≤ 1/16)
    {r : ℝ} (lo : 1 - amplitude k ≤ r) (hi : r ≤ 1 + amplitude k) :
    Real.exp (-(k:ℝ)) / 2 ≤ weight k r ∧
    Real.exp (-(k:ℝ) * r^2) ≤ 2 * Real.exp (-(k:ℝ)) := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hd := amplitude_pos hk
  have hd' : amplitude k ≤ 1/16 := by nlinarith
  have h₁ : -(1/4:ℝ) ≤ (k:ℝ) * (1 - r^2) := by
    have hh : r^2 ≤ 1 + 3 * amplitude k := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ k by positivity)]
  have h₂ : -(1/4:ℝ) ≤ (k:ℝ) * (r^2 - 1) := by
    have hh : 1 - 2 * amplitude k ≤ r^2 := by nlinarith [sq_nonneg (r-1)]
    nlinarith [mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ k by positivity)]
  have hp : (3:ℝ)/4 ≤ r^(k+1) := by
    have hb := one_add_mul_le_pow (a:=r-1) (by linarith) (k+1)
    rw [Nat.cast_add_one, show 1+(r-1)=r by ring] at hb
    nlinarith [mul_le_mul_of_nonneg_left lo (show (0:ℝ) ≤ k by positivity)]
  have h₃ : 3/4 * Real.exp (-(k:ℝ)) ≤ Real.exp (-(k:ℝ) * r^2) := by
    have hl := Real.add_one_le_exp ((k:ℝ) * (1 - r^2))
    convert mul_le_mul_of_nonneg_right (show (3:ℝ)/4 ≤ Real.exp ((k:ℝ)*(1-r^2)) by linarith)
      (Real.exp_pos (-(k:ℝ))).le using 1
    rw [← Real.exp_add]
    ring_nf
  constructor
  · unfold weight
    nlinarith [mul_le_mul h₃ hp (by norm_num) (Real.exp_pos _).le, Real.exp_pos (-(k:ℝ))]
  · have hl := Real.add_one_le_exp ((k:ℝ) * (r^2 - 1))
    have hu := mul_le_mul_of_nonneg_right
      (show (1:ℝ)/2 ≤ Real.exp ((k:ℝ)*(r^2-1)) by linarith) (Real.exp_pos (-(k:ℝ) * r^2)).le
    rw [← Real.exp_add, show (k:ℝ)*(r^2-1) + -(k:ℝ)*r^2 = -(k:ℝ) by ring] at hu
    linarith

open Real MeasureTheory intervalIntegral

def radius (k : ℕ) (t : ℝ) := 1 + amplitude k * cos (k*t)

private theorem shell {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    1 - amplitude k ≤ radius k t ∧ radius k t ≤ 1 + amplitude k := by
  unfold radius
  constructor
  · nlinarith [neg_one_le_cos (k*t), amplitude_pos hk]
  · nlinarith [cos_le_one (k*t), amplitude_pos hk]

def vacuum (k : ℕ) :=
  (∫ t in 0..2*π, exp (-(k:ℝ) * (radius k t)^2)) / (2*π)

theorem vacuum_bounds {k : ℕ} (hk : 1 ≤ k) (h : (k:ℝ) * amplitude k ≤ 1/16) :
    0 < vacuum k ∧ vacuum k ≤ 2 * exp (-(k:ℝ)) := by
  have hp : 0 < 2 * π := by positivity
  have hc : Continuous fun t => exp (-(k:ℝ) * (radius k t)^2) := by
    unfold radius
    fun_prop
  unfold vacuum
  constructor
  · apply div_pos _ hp
    exact integral_pos hp hc.continuousOn (fun _ _ => (exp_pos _).le)
      ⟨0, ⟨le_rfl, hp.le⟩, exp_pos _⟩
  · apply (div_le_iff₀ hp).mpr
    have hu := integral_mono_on (μ:=volume) hp.le (hc.intervalIntegrable _ _)
      ((continuous_const (y:=2 * exp (-(k:ℝ)))).intervalIntegrable _ _) (fun t _ =>
        (radial hk h (shell hk t).1 (shell hk t).2).2)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hu
    linarith

theorem angle_sq {k : ℕ} (hk : 1 ≤ k) :
    (∫ t in 0..2*π, cos (k*t)^2) = π := by
  have h0 : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hsin : sin ((k:ℝ)*(2*π)) = 0 := by
    convert sin_nat_mul_pi (2*k) using 2
    push_cast
    ring
  rw [integral_comp_mul_left (fun x => cos x ^ 2) h0, integral_cos_sq, hsin, mul_zero, mul_zero, sin_zero]
  simp only [smul_eq_mul]
  field_simp
  ring

private theorem wt_cont (k : ℕ) : Continuous (weight k) := by
  unfold weight
  fun_prop

def projection (k : ℕ) (t : ℝ) :=
  cos (k*t) * ∫ r in 1..radius k t, weight k r

theorem projection_lb {k : ℕ} (hk : 1 ≤ k) (h : (k:ℝ) * amplitude k ≤ 1/16) (t : ℝ) :
    amplitude k * (exp (-(k:ℝ)) / 2) * cos (k*t)^2 ≤ projection k t := by
  have hd := amplitude_pos hk
  have hr := shell hk t
  unfold projection
  rcases le_total 0 (cos (k*t)) with hc|hc
  · have hu : 1 ≤ radius k t := by unfold radius; nlinarith
    have hm := integral_mono_on (μ:=volume) hu
      ((continuous_const (y:=exp (-(k:ℝ))/2)).intervalIntegrable _ _)
      ((wt_cont k).intervalIntegrable _ _) (fun x hx =>
        (radial hk h (by linarith [hx.1]) (hx.2.trans hr.2)).1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    have hb := mul_le_mul_of_nonneg_left hm hc
    unfold radius at *
    linarith
  · have hu : radius k t ≤ 1 := by unfold radius; nlinarith
    have hm := integral_mono_on (μ:=volume) hu
      ((continuous_const (y:=exp (-(k:ℝ))/2)).intervalIntegrable _ _)
      ((wt_cont k).intervalIntegrable _ _) (fun x hx =>
        (radial hk h (hr.1.trans hx.1) (by linarith [hx.2])).1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    rw [integral_symm]
    have hb := mul_le_mul_of_nonpos_left hm hc
    unfold radius at *
    linarith

def meanProjection (k : ℕ) := (∫ t in 0..2*π, projection k t) / π

theorem mean_lb {k : ℕ} (hk : 1 ≤ k) (h : (k:ℝ) * amplitude k ≤ 1/16) :
    amplitude k * (exp (-(k:ℝ)) / 2) ≤ meanProjection k := by
  have hi := continuous_primitive (μ:=volume) (fun a b => (wt_cont k).intervalIntegrable a b) 1
  have hp : Continuous (projection k) := by
    unfold projection
    exact (show Continuous (fun t : ℝ => cos (k*t)) by fun_prop).mul
      (hi.comp (show Continuous (radius k) by unfold radius; fun_prop))
  have hl : Continuous (fun t : ℝ => amplitude k * (exp (-(k:ℝ)) / 2) * cos (k*t)^2) := by fun_prop
  have hm := integral_mono_on (μ:=volume) (show (0:ℝ) ≤ 2*π by positivity)
    (hl.intervalIntegrable _ _) (hp.intervalIntegrable _ _) (fun t _ => projection_lb hk h t)
  rw [intervalIntegral.integral_const_mul, angle_sq hk] at hm
  exact (le_div_iff₀ pi_pos).mpr hm

/-- Signed real component in the phase convention with positive radial prefactor.
The determinant test below accepts either sign and any imaginary component. -/
def cross (k : ℕ) := (k:ℝ) * √((2*(k:ℝ))^k / k.factorial) * meanProjection k

theorem cross_bound {k : ℕ} (hk : 1 ≤ k) (h : (k:ℝ) * amplitude k ≤ 1/16) :
    (k:ℝ)^2 * (amplitude k^2 * 2^k) * exp (-(k:ℝ)) * mass k k ≤ 4 * cross k ^ 2 := by
  have hp := mean_lb hk h
  have hd := amplitude_pos hk
  have hsq : (amplitude k * (exp (-(k:ℝ)) / 2))^2 ≤ meanProjection k ^ 2 :=
    pow_le_pow_left₀ (by positivity) hp 2
  have hv := mul_le_mul_of_nonneg_left hsq
    (show (0:ℝ) ≤ 4*(k:ℝ)^2 * ((2*(k:ℝ))^k/k.factorial) by positivity)
  unfold cross mass
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  rw [mul_pow (2:ℝ)] at hv ⊢
  convert hv using 1 <;> ring

/-- Given any fixed high-diagonal constant, the explicit polar integrals give
a negative Hermitian minor for all sufficiently large frequencies. We need only
a lower bound on the squared modulus of the actual entry, so a phase is harmless. -/
theorem endpoint_eventually (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ k : ℕ in atTop, ∀ b u v : ℝ, b ≤ C * √(k:ℝ) → cross k ^ 2 ≤ u^2+v^2 →
      ∃ x y z : ℝ, 0 < x^2+y^2+z^2 ∧ hermitianForm (vacuum k) b u v x y z < 0 := by
  have ht : Tendsto (fun k : ℕ => √(k:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [small, eventually_ge_atTop 1, ht.eventually (eventually_gt_atTop (128*C))]
    with k h hk hlarge
  intro b u v hb huv
  have ha := vacuum_bounds hk h
  exact endpoint_witness (law k) (Real.one_le_sqrt.mpr (by exact_mod_cast hk))
    (Real.mul_self_sqrt (by positivity)) (balance k hk) (exp_pos _) hC hlarge ha.1 ha.2 hb
    ((cross_bound hk h).trans (mul_le_mul_of_nonneg_left huv (by norm_num)))

#print axioms mass_total
#print axioms mode
#print axioms small
#print axioms vacuum_bounds
#print axioms projection_lb
#print axioms mean_lb
#print axioms cross_bound
#print axioms endpoint_eventually

end Wigner.Strip.Endpoint

