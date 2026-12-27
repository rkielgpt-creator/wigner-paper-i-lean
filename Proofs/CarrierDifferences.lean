module
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

/-!
# Real forward differences of a two-variable power series

OUR-ADAPTATION of Ryan Kielhorn's Wigner project, Paper I, `unbounded.tex`
lines 324–332 (ub:kernel). Both variables use the same positive real step.
The finite differences annihilate lower powers. After this cancellation,
the series at one fixed positive step dominates the series at smaller steps.
-/

noncomputable section
namespace Wigner.NegativeCorrection
open Filter Topology
open scoped ComplexConjugate fwdDiff

/-- Order `i` in the real forward-difference matrix. The binomial vanishes
for `a > i`, allowing all rows to use the same sample list. -/
def carrierDiffWeight (h : ℝ) (i a : ℕ) : ℂ :=
  (-1 : ℂ) ^ (i - a) * i.choose a / ((h : ℂ) ^ i * i.factorial)

theorem carrierDiffWeight_conj (h : ℝ) (i a : ℕ) :
    conj (carrierDiffWeight h i a) = carrierDiffWeight h i a := by
  simp [carrierDiffWeight]

private def diffMoment (i m : ℕ) : ℂ :=
  Δ_[(1 : ℂ)]^[i] (fun z : ℂ => z ^ m) 0 / i.factorial

private theorem diffMoment_lt {i m : ℕ} (hm : m < i) : diffMoment i m = 0 := by
  rw [diffMoment, fwdDiff_iter_pow_eq_zero_of_lt hm, Pi.zero_apply, zero_div]

private theorem diffMoment_self (i : ℕ) : diffMoment i i = 1 := by
  rw [diffMoment, fwdDiff_iter_eq_factorial, Pi.natCast_apply,
    div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i))]

private theorem diffMoment_sum {N i : ℕ} (hi : i ≤ N) (m : ℕ) :
    Δ_[(1 : ℂ)]^[i] (fun z : ℂ => z ^ m) 0 =
      ∑ a : Fin (N+1), (-1 : ℂ) ^ (i - a.val) * i.choose a.val * (a.val : ℂ) ^ m := by
  rw [fwdDiff_iter_eq_sum_shift,
    Fin.sum_univ_eq_sum_range (fun a => (-1 : ℂ) ^ (i - a) * i.choose a * (a : ℂ) ^ m)]
  simp only [nsmul_one, zero_add, zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_natCast]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hi)) ?_
  intro a _ ha
  have hia : i < a := Nat.le_of_not_lt (mt Finset.mem_range.mpr ha)
  simp [Nat.choose_eq_zero_of_lt hia]

private theorem carrierDiffWeight_monomial {h : ℝ} (hh : 0 < h) {N i : ℕ}
    (hi : i ≤ N) (m : ℕ) :
    (∑ a : Fin (N+1), carrierDiffWeight h i a.val * ((a.val : ℂ) * h) ^ m) =
      diffMoment i m * (h : ℂ) ^ (m - i) := by
  calc
    _ = diffMoment i m * ((h : ℂ) ^ m * ((h : ℂ) ^ i)⁻¹) := by
      rw [diffMoment, diffMoment_sum hi]
      simp only [carrierDiffWeight, div_eq_mul_inv, mul_inv, mul_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    _ = _ := by
      rcases lt_or_ge m i with hmi | hmi
      · rw [diffMoment_lt hmi, zero_mul, zero_mul]
      · rw [pow_sub₀ _ (Complex.ofReal_ne_zero.mpr hh.ne') hmi]

/-- A fixed positive step supplies a summable majorant, even if the degree map
has infinite fibers. -/
private theorem tendsto_power_sum {ι : Type*} (u : ι → ℂ) (n : ι → ℕ) {g : ℝ → ℂ}
    (hg : ∀ᶠ (h : ℝ) in 𝓝[>] (0 : ℝ), HasSum (fun p => u p * (h : ℂ) ^ n p) (g h)) :
    Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (∑' p, u p * (0 : ℂ) ^ n p)) := by
  have hpos : ∀ᶠ (h : ℝ) in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
  obtain ⟨t, ht, hsum⟩ := (hpos.and hg).exists
  have hcont : ContinuousOn (fun x : ℝ => ∑' p, u p * (x : ℂ) ^ n p) (Set.Icc 0 t) := by
    refine continuousOn_tsum (f := fun p (x : ℝ) => u p * (x : ℂ) ^ n p)
      (fun p => (continuous_const.mul (Complex.continuous_ofReal.pow _)).continuousOn)
      hsum.summable.norm ?_
    intro p x hx
    simp only [norm_mul, norm_pow, Complex.norm_of_nonneg hx.1, Complex.norm_of_nonneg ht.le]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 _) (norm_nonneg _)
  have hm : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Icc 0 t] 0 := by
    refine le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_)
    filter_upwards [hpos, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with h hh hht
    exact ⟨hh.le, le_of_lt hht⟩
  have hl := (hcont 0 ⟨le_rfl, ht.le⟩).tendsto.mono_left hm
  simp only [Complex.ofReal_zero] at hl
  exact hl.congr' (hg.mono fun _ h => h.tsum_eq)

private theorem diffMoment_power_zero {i m : ℕ} (h : m ≠ i) :
    diffMoment i m * (0 : ℂ) ^ (m - i) = 0 := by
  rcases h.lt_or_gt with hm | hm
  · rw [diffMoment_lt hm, zero_mul]
  · rw [zero_pow (Nat.sub_pos_of_lt hm).ne', mul_zero]

private theorem diffPower_sum_zero (c : ℕ → ℕ → ℂ) (i j : ℕ) :
    (∑' p : ℕ × ℕ, c p.1 p.2 * diffMoment i p.1 * diffMoment j p.2 *
      (0 : ℂ) ^ ((p.1 - i) + (p.2 - j))) = c i j := by
  rw [tsum_eq_single (i, j)]
  · simp [diffMoment_self]
  · rintro ⟨m, n⟩ h
    change c m n * diffMoment i m * diffMoment j n * (0 : ℂ) ^ ((m - i) + (n - j)) = 0
    rw [pow_add, show ∀ x y z a d : ℂ, x * y * z * (a * d) = x * (y * a) * (z * d)
      from fun x y z a d => by ring]
    by_cases hi : m = i
    · have hj : n ≠ j := fun hj => h (Prod.ext hi hj)
      rw [diffMoment_power_zero hj, mul_zero]
    · rw [diffMoment_power_zero hi, mul_zero, zero_mul]

/-- Recover a coefficient by applying the same real forward-difference matrix
in the two independent variables. The weights include both factorials. -/
theorem tendsto_carrierDiff {K : ℂ → ℂ → ℂ} {c : ℕ → ℕ → ℂ} {b : ℝ}
    (hb : 0 < b)
    (hc : ∀ z w : ℂ, ‖z - (b : ℂ)‖ < b → ‖w - (b : ℂ)‖ < b →
      HasSum (fun p : ℕ × ℕ => c p.1 p.2 * (z - (b : ℂ)) ^ p.1 *
        (w - (b : ℂ)) ^ p.2) (K z w))
    (N i j : ℕ) (hi : i ≤ N) (hj : j ≤ N) :
    Tendsto (fun h : ℝ => ∑ a : Fin (N+1), ∑ d : Fin (N+1),
      carrierDiffWeight h i a.val * conj (carrierDiffWeight h j d.val) *
        K ((b : ℂ) + (a.val : ℂ) * h) ((b : ℂ) + (d.val : ℂ) * h))
      (𝓝[>] 0) (𝓝 (c i j)) := by
  have hnear : ∀ᶠ (h : ℝ) in 𝓝[>] (0 : ℝ), ∀ a : Fin (N+1),
      ‖((b : ℂ) + (a.val : ℂ) * h) - b‖ < b := by
    refine eventually_all.mpr fun a => ?_
    have hl : Continuous (fun h : ℝ => ‖((b : ℂ) + (a.val : ℂ) * h) - b‖) :=
      ((continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).sub
        continuous_const).norm
    exact ((hl.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_lt_const (by simpa using hb)
  rw [← diffPower_sum_zero c i j]
  apply tendsto_power_sum (fun p : ℕ × ℕ => c p.1 p.2 * diffMoment i p.1 * diffMoment j p.2)
    (fun p => (p.1 - i) + (p.2 - j))
  have hpos : ∀ᶠ (h : ℝ) in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
  filter_upwards [hnear, hpos] with h hn hh
  have hs (a d : Fin (N+1)) := (hc _ _ (hn a) (hn d)).mul_left
    (carrierDiffWeight h i a.val * conj (carrierDiffWeight h j d.val))
  refine (hasSum_sum (s := Finset.univ) fun a _ =>
    hasSum_sum (s := Finset.univ) fun d _ => hs a d).congr_fun ?_
  intro p
  calc
    _ = c p.1 p.2 *
        (∑ a : Fin (N+1), carrierDiffWeight h i a.val * ((a.val : ℂ) * h) ^ p.1) *
        (∑ d : Fin (N+1), carrierDiffWeight h j d.val * ((d.val : ℂ) * h) ^ p.2) := by
      rw [carrierDiffWeight_monomial hh hi, carrierDiffWeight_monomial hh hj, pow_add]
      ring
    _ = _ := by
      rw [Finset.mul_sum _ _ (c p.1 p.2), Finset.sum_mul]
      simp only [Finset.mul_sum, add_sub_cancel_left, carrierDiffWeight_conj]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => by ring

#print axioms carrierDiffWeight_conj
#print axioms tendsto_carrierDiff

end Wigner.NegativeCorrection
