module
public import ExteriorRadonAE

@[expose] public section

/-! Translating the physical line, the chord and the Abel filter. The local
chart requires the inner collar only along the actual projection segment. -/

noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Set Filter Topology Wigner.Strip.Interior Metric

variable {K V W : Set ℂ} {R δ ε a b t : ℝ} {g : ℂ → ℂ}

/-- Subtract a displacement of size c along the normal to the line. -/
def shiftAlongNormal (K : Set ℂ) (t c : ℝ) : Set ℂ :=
  (fun z => z - ray t c 0) '' K

theorem shiftAlongNormal_compact (hk : IsCompact K) (t c : ℝ) :
    IsCompact (shiftAlongNormal K t c) := hk.image (continuous_id.sub continuous_const)

theorem shiftAlongNormal_projection (hp : lineProjection t '' K = Icc a b) (c : ℝ) :
    lineProjection t '' shiftAlongNormal K t c = Icc (a-c) (b-c) := by
  have he (z : ℂ) : lineProjection t (z - ray t c 0) = lineProjection t z - c := by
    have hn := lineProjection_ray t c 0
    simp only [lineProjection, Complex.sub_re, Complex.sub_im] at hn ⊢
    linarith
  rw [shiftAlongNormal, image_image, ← image_sub_const_Icc, ← hp, image_image]
  simp_rw [he]

theorem ray_mem_shiftAlongNormal (K : Set ℂ) (t c q p : ℝ) :
    ray t q p ∈ shiftAlongNormal K t c ↔ ray t (q+c) p ∈ K := by
  have he : ray t q p + ray t c 0 = ray t (q+c) p := by
    simp only [ray, coordinate, Complex.ofReal_add, Complex.ofReal_zero]
    ring
  rw [← he]
  constructor
  · rintro ⟨z,hz,h⟩
    rw [← h, sub_add_cancel]
    exact hz
  · intro h
    exact ⟨_, h, add_sub_cancel_right _ _⟩

/-- Exact physical translation, with no regularity assumptions on the body. -/
theorem chordSlice_shiftAlongNormal (K : Set ℂ) (t c q : ℝ) :
    chordSlice (shiftAlongNormal K t c) t q = chordSlice K t (q+c) := by
  apply integral_congr_ae
  filter_upwards with p
  by_cases h : ray t (q+c) p ∈ K <;> simp [Set.indicator, ray_mem_shiftAlongNormal, h]

theorem chordRamp_shiftAlongNormal (K : Set ℂ) (s t c x : ℝ) :
    chordRamp s (shiftAlongNormal K t c) t x = chordRamp s K t (x+c) := by
  unfold chordRamp
  conv_rhs => rw [← integral_add_right_eq_self _ c]
  simp_rw [chordSlice_shiftAlongNormal, add_sub_add_right_eq_sub]

#print axioms shiftAlongNormal_projection
#print axioms chordSlice_shiftAlongNormal
#print axioms chordRamp_shiftAlongNormal

/-- A chart with a common upper bound on the half-width, and a complex
collar of the actual segment in each direction. -/
structure SegmentRampChart (R δ ε : ℝ) (V W : Set ℂ) (K : Set ℂ) (t a b : ℝ)
    (g : ℂ → ℂ) : Prop where
  width : 0 < δ
  error : 0 ≤ ε
  convex : Convex ℝ V
  opened : IsOpen V
  inner : ∀ y ∈ Icc a b, closedBall (y : ℂ) (3 * δ) ⊆ V
  outer : ∀ z ∈ V, closedBall z δ ⊆ W
  order : a < b
  halfWidth : (b - a)/2 ≤ R
  analytic : AnalyticOnNhd ℂ g W
  close : ∀ z ∈ W, ‖g z - 1‖ ≤ ε
  real : ∀ y ∈ Ioo a b, (g y).im = 0
  chord : chordSlice K t =ᵐ[volume] (Ioc a b).indicator (fun u : ℝ =>
    2 * (↑(Real.sqrt ((u - a) * (b - u))) : ℂ) * g u)

namespace SegmentRampChart
variable (h : SegmentRampChart R δ ε V W K t a b g)
include h

theorem recenter :
    let c := (a+b)/2
    let τ := fun z : ℂ => z + (c:ℂ)
    RampChart ((b-a)/2) δ ε (τ ⁻¹' V) (τ ⁻¹' W)
      (shiftAlongNormal K t c) t (a-c) (b-c) (g ∘ τ) := by
  intro c τ
  have h₁ : -((b-a)/2) = a-c := by unfold c; ring
  have h₂ : (b-a)/2 = b-c := by unfold c; ring
  have hball {x z : ℂ} {r : ℝ} (hz : z ∈ closedBall x r) :
      τ z ∈ closedBall (τ x) r := by
    simpa only [τ, mem_closedBall, dist_add_right] using hz
  refine ⟨half_pos (sub_pos.mpr h.order), h.width, h.error,
    h.convex.translate_preimage_left _, h.opened.preimage (by unfold τ; fun_prop),
    ?_, ?_, h₁.le, sub_lt_sub_right h.order c, h₂.ge,
    h.analytic.comp (analyticOnNhd_id.add analyticOnNhd_const) (fun _ hz => hz),
    fun z hz => h.close _ hz, ?_, ?_⟩
  · intro y hy z hz
    have hy' : y+c ∈ Icc a b := by
      rw [h₁,h₂,← preimage_add_const_Icc] at hy
      exact hy
    apply h.inner _ hy'
    rw [Complex.ofReal_add]
    exact hball hz
  · intro z hz w hw
    exact h.outer _ hz (hball hw)
  · intro y hy
    rw [← preimage_add_const_Ioo] at hy
    simpa only [Function.comp_apply, τ, Complex.ofReal_add] using h.real (y+c) hy
  · have hch := (measurePreserving_add_right volume c).quasiMeasurePreserving.ae_eq_comp h.chord
    filter_upwards [hch] with y hy
    rw [chordSlice_shiftAlongNormal, ← preimage_add_const_Ioc]
    simp only [Function.comp_apply] at hy
    rw [hy, ← Set.indicator_comp_right (fun y => y+c)]
    simp only [Set.indicator, Function.comp_apply, τ, Complex.ofReal_add]
    rw [show y - (a-c) = y+c-a by ring, show b-c-y = b-(y+c) by ring]

#print axioms recenter
end SegmentRampChart
end Wigner.Fock
