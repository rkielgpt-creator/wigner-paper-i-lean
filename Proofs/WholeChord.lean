module
public import FamilyRamp
public import InteriorIntegral
public import ExteriorChord

@[expose] public section

/-! Whole-line weak limit of the physical filter, with interior and exterior
pieces. The values at the two endpoints are immaterial. -/
noncomputable section
namespace Wigner.Strip.Interior
open Set MeasureTheory Real Filter Topology Wigner.Fock
open scoped Interval

variable {R δ ε t a b s x : ℝ} {V W K : Set ℂ} {g : ℂ → ℂ}

def lineResponse (K : Set ℂ) (t a b : ℝ) (g : ℂ → ℂ) (x : ℝ) : ℂ :=
  if x ∈ Ioo a b then interiorF g a b x else (exteriorBeta K t x : ℂ)

namespace RampChart
variable (h : RampChart R δ ε V W K t a b g)
include h

theorem ae_lineResponse (hk : IsCompact K) (hp : lineProjection t '' K ⊆ Icc a b) :
    ∀ᵐ x : ℝ, Tendsto (fun s => 1 - (2 : ℂ)⁻¹ * chordRamp s K t x)
      (𝓝[>] 0) (𝓝 (lineResponse K t a b g x)) := by
  have hna : ∀ᵐ x : ℝ, x ≠ a := by simp [ae_iff, measure_singleton]
  have hnb : ∀ᵐ x : ℝ, x ≠ b := by simp [ae_iff, measure_singleton]
  filter_upwards [hna, hnb] with x hxa hxb
  unfold lineResponse
  split_ifs with hx
  · exact interior_chordRamp_limit h.convex h.opened (h.analytic.mono h.sub)
      (h.mem_segment (left_mem_Icc.mpr h.order.le))
      (h.mem_segment (right_mem_Icc.mpr h.order.le)) h.real h.chord hx
  · exact exterior_chord hk fun hy =>
      hx ⟨lt_of_le_of_ne (hp hy).1 hxa.symm, lt_of_le_of_ne (hp hy).2 hxb⟩

#print axioms ae_lineResponse

theorem whole_chordRamp (hk : IsCompact K) (hp : lineProjection t '' K ⊆ Icc a b)
    {φ : ℝ → ℂ} (hφ : Integrable φ)
    {B : ℝ} (hB : 0 ≤ B) (hlocal : ∀ x ∈ Ioc (-R - δ) (R + δ), ‖φ x‖ ≤ B) :
    Tendsto (fun s => ∫ x : ℝ, (1 - (2 : ℂ)⁻¹ * chordRamp s K t x) * φ x)
      (𝓝[>] 0) (𝓝 (∫ x : ℝ, lineResponse K t a b g x * φ x)) := by
  have hR := h.radius
  have hd := h.width
  have he := h.error
  let M := rampFactorBound R δ ε
  let J := Ioc (-R - δ) (R + δ)
  let F := fun x => rampFarBound R δ ε * ‖φ x‖
  let A := fun x => M + M * M + M * segmentRootMajorant a b x
  let G := J.indicator (fun x => B * A x)
  have hM : 0 ≤ M := by unfold M rampFactorBound; positivity
  have hfar : 0 ≤ rampFarBound R δ ε := by unfold rampFarBound; positivity
  have hF : Integrable F := hφ.norm.const_mul _
  have hlr : -R - δ ≤ R + δ := by linarith
  have hA : IntervalIntegrable A volume (-R - δ) (R + δ) :=
    intervalIntegrable_const.add ((intervalIntegrable_segmentRootMajorant a b _ _).const_mul M)
  have hG : Integrable G := (integrable_indicator_iff measurableSet_Ioc).mpr
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hlr).mp (hA.const_mul B))
  refine tendsto_integral_filter_of_dominated_convergence (F + G) ?_ ?_ (hF.add hG) ?_
  · filter_upwards [Ioc_mem_nhdsGT hd] with s hs
    exact (h.test_bound hs hφ hB hlocal).1.aestronglyMeasurable
  · filter_upwards [Ioc_mem_nhdsGT hd] with s hs
    have hna : ∀ᵐ x : ℝ, x ≠ a := by simp [ae_iff, measure_singleton]
    have hnb : ∀ᵐ x : ℝ, x ≠ b := by simp [ae_iff, measure_singleton]
    filter_upwards [hna, hnb] with x hxa hxb
    have ha := h.mem_segment (left_mem_Icc.mpr h.order.le)
    have hb := h.mem_segment (right_mem_Icc.mpr h.order.le)
    have hg := h.analytic.mono h.sub
    have eq := chordRamp_eq_normalized h.convex hg ha hb h.order h.real h.chord hs.1 x
    rw [norm_mul, eq, Complex.norm_real, Real.norm_eq_abs, Pi.add_apply]
    refine (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (norm_nonneg _)).trans ?_
    by_cases hx : x ∈ J
    · apply le_add_of_nonneg_of_le (show 0 ≤ F x by unfold F; positivity)
      unfold G
      rw [indicator_of_mem hx, mul_comm]
      obtain ⟨hz,hf,hg',hd',hr⟩ := h.factor_bounds (Ioc_subset_Icc_self hx) (Ioc_subset_Icc_self hs)
      have him : 0 < ((x : ℂ) + s * Complex.I).im := by simpa using hs.1
      have hdr : ‖deriv (segmentRoot a b) (x + s * Complex.I)‖ ≤ segmentRootMajorant a b x := by
        simpa using norm_deriv_segmentRoot_le h.order him (by simpa using hxa) (by simpa using hxb)
      exact mul_le_mul (hlocal x hx) ((norm_normalized_deriv_le h.convex h.opened hg ha hb
        h.order hz him hf hg' hd' hr).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hdr hM)))
        (norm_nonneg _) hB
    · unfold G
      rw [indicator_of_notMem hx, add_zero]
      exact mul_le_mul_of_nonneg_right (h.normalized_far hs.1 hx) (norm_nonneg _)
  · filter_upwards [h.ae_lineResponse hk hp] with x hx
    exact hx.mul tendsto_const_nhds

#print axioms whole_chordRamp
end RampChart
end Wigner.Strip.Interior
