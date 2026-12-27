module
public import WignerTubeTailUniformAstra
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
/-! The §6.4 discards select entire smooth dyadic bands. We estimate
the sum of the integrals of the operator norms, with the exact two
index tests. The functions are arbitrary under the bounded overlap
and lower support bounds of such a partition. No side condition on
the upper indices, a radial cutoff, or the size of Rη is required. -/
noncomputable section
namespace Flandrin.OpposingGlobal.Tail
open MeasureTheory Real Wigner.Opposing.Tube

/-- Lower bounds for |z| and |g| in τ=qz, γ=ηg convert the two
index tests into a support bound. Both signs are allowed. -/
theorem discarded_of_indices {ε R q η a d c : ℝ} {p : ℝ × ℝ} (_hq : 0 ≤ q) (hη : 0 ≤ η)
    (ha : 0 < a) (hd : 0 < d) (hτ : a*q ≤ |p.1|)
    (hγ : d*η ≤ |gamma (shearB ε) p.1 p.2|) (hcut : √R ≤ q ∨ c ≤ q*η) :
    discarded ε (a*√R) (a*d*c) p := by
  rcases hcut with h|h
  · exact Or.inl ((mul_le_mul_of_nonneg_left h ha.le).trans hτ)
  · right
    calc
      _ ≤ a*d*(q*η) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = (a*q)*(d*η) := by ring
      _ ≤ _ := mul_le_mul hτ hγ (by positivity) (abs_nonneg _)

/-- A single majorant for every finite selection, summed in absolute
value before integration. This is the bounded-overlap estimate. -/
theorem finite_discarded_majorant {ι : Type*} {ε σ R δ M w c B : ℝ} {j : ℕ} {χ : ℝ → ℝ}
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hσR : σ*R = 1)
    (hδ : δ ≤ 1/(16*shearB ε)) (hj : j ≤ 2) (hχ : ∀ u, |χ u| ≤ M)
    (hχsupp : ∀ u, δ < |u| → χ u = 0) (hw : 0 < w) (hc : 0 < c)
    (m : ι → ℝ × ℝ → ℂ) (s : Finset ι) (p : ℝ × ℝ)
    (hB : ∑ i ∈ s, ‖m i p‖ ≤ B) (hs : ∀ i, m i p ≠ 0 → discarded ε w c p) :
    ∑ i ∈ s, ‖m i p • tubeWeightedAction (globalShearFamily 4 ε hσ) ε σ R j χ p‖
      ≤ B * majorant ε σ w c M p := by
  have h₀ := Finset.sum_nonneg (s:=s) (fun i _ => norm_nonneg (m i p))
  simp only [norm_smul, ← Finset.sum_mul]
  by_cases hp : discarded ε w c p
  · exact mul_le_mul hB (discarded_bound hσ hσ1 hσR hδ hj hχ hχsupp hw hc hp)
      (norm_nonneg _) (h₀.trans hB)
  · have hz (i : ι) : m i p = 0 := by_contra fun h => hp (hs i h)
    simp only [hz, norm_zero, Finset.sum_const_zero, zero_mul]
    exact mul_nonneg (h₀.trans hB) (majorant_nonneg ε hσ hw hc ((abs_nonneg _).trans (hχ 0)) p)

/-- Absolute summation over arbitrary countable families of discarded
bands. The sum of the physical integrals equals the integral of the
sum, in operator norm. -/
theorem discarded_bands_uniform {ι : Type*} [Countable ι] {ε R δ M a d c B : ℝ}
    {j : ℕ} {χ : ℝ → ℝ}
    (hε : 0 < ε) (hR : 1 ≤ R) (hδ : δ ≤ 1/(16*shearB ε)) (hj : j ≤ 2)
    (hχc : Continuous χ) (hχ : ∀ u, |χ u| ≤ M) (hχsupp : ∀ u, δ < |u| → χ u = 0)
    (ha : 0 < a) (hd : 0 < d) (hc : 0 < c)
    (q η : ι → ℝ) (hq : ∀ i, 0 ≤ q i) (hη : ∀ i, 0 ≤ η i)
    (hcut : ∀ i, √R ≤ q i ∨ c ≤ q i * η i)
    (m : ι → ℝ × ℝ → ℂ) (hm : ∀ i, Measurable (m i))
    (hov : ∀ (s : Finset ι) (p : ℝ × ℝ), ∑ i ∈ s, ‖m i p‖ ≤ B)
    (hs : ∀ i p, m i p ≠ 0 → a*q i ≤ |p.1| ∧ d*η i ≤ |gamma (shearB ε) p.1 p.2|) :
    let A := tubeWeightedAction (globalShearFamily 4 ε (inv_pos.mpr (zero_lt_one.trans_le hR)))
      ε R⁻¹ R j χ
    let F := fun i p => m i p • A p
    (∀ i, Integrable (F i) (volume : Measure (ℝ × ℝ))) ∧
    Summable (fun i => ∫ p : ℝ × ℝ, ‖F i p‖) ∧
    (∑' i, ∫ p : ℝ × ℝ, ‖F i p‖) ≤ B * allowance ε M a (a*d*c) ∧
    Summable (fun i => ‖∫ p : ℝ × ℝ, F i p‖) ∧
    (∑' i, ‖∫ p : ℝ × ℝ, F i p‖) ≤ B * allowance ε M a (a*d*c) ∧
    HasSum (fun i => ∫ p : ℝ × ℝ, F i p)
      (∫ p : ℝ × ℝ, (∑' i, m i p) • A p) := by
  intro A F
  have hR₀ := zero_lt_one.trans_le hR
  have hσ := inv_pos.mpr hR₀
  have hσR := inv_mul_cancel₀ hR₀.ne'
  have hw : 0 < a*√R := by positivity
  have hcut' : 0 < a*d*c := by positivity
  have hs' (i : ι) (p : ℝ × ℝ) (hp : m i p ≠ 0) :
      discarded ε (a*√R) (a*d*c) p :=
    discarded_of_indices (hq i) (hη i) ha hd (hs i p hp).1 (hs i p hp).2 (hcut i)
  have hi (i : ι) : Integrable (F i) (volume : Measure (ℝ × ℝ)) := by
    have hiB (p : ℝ × ℝ) : ‖m i p‖ ≤ B := by simpa using hov {i} p
    exact (uniform_discarded_tube hε hσ hR hσR hδ hj hχc hχ hχsupp ha hcut'
      (hm i) hiB (hs' i)).1
  have hsB (s : Finset ι) :
      ∑ i ∈ s, (∫ p : ℝ × ℝ, ‖F i p‖) ≤ B * allowance ε M a (a*d*c) := by
    obtain ⟨hg,hg'⟩ := majorant_integrable_mass ε M hσ hw hcut'
    have hscale : (a*√R)^2*R⁻¹ = a^2 := by
      rw [mul_pow,Real.sq_sqrt hR₀.le,mul_assoc,mul_inv_cancel₀ hR₀.ne',mul_one]
    rw [hscale] at hg'
    rw [← integral_finsetSum s (fun i _ => (hi i).norm)]
    refine (integral_mono (integrable_finsetSum s (fun i _ => (hi i).norm))
      (hg.const_mul B) ?_).trans_eq ?_
    · exact fun p => finite_discarded_majorant hσ (inv_le_one_of_one_le₀ hR) hσR hδ hj hχ
        hχsupp hw hcut' m s p (hov s p) (fun i => hs' i p)
    · rw [integral_const_mul,hg']; rfl
  have h₀ : 0 ≤ fun i => ∫ p : ℝ × ℝ, ‖F i p‖ :=
    fun i => integral_nonneg (fun _ => norm_nonneg _)
  have hL := summable_of_sum_le h₀ hsB
  have hL' := Real.tsum_le_of_sum_le h₀ hsB
  have hn (i : ι) : ‖∫ p : ℝ × ℝ, F i p‖ ≤ ∫ p : ℝ × ℝ, ‖F i p‖ :=
    norm_integral_le_integral_norm _
  have hOp := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hn hL
  refine ⟨hi,hL,hL',hOp,(hOp.tsum_le_tsum hn hL).trans hL',?_⟩
  have he (p : ℝ × ℝ) : ∑' i, F i p = (∑' i, m i p) • A p := by
    have hm' := summable_of_sum_le (f:=fun i => ‖m i p‖) (fun _ => norm_nonneg _) (fun s => hov s p)
    exact hm'.of_norm.tsum_smul_const (A p)
  simpa only [he] using hasSum_integral_of_summable_integral_norm hi hL

end Flandrin.OpposingGlobal.Tail
