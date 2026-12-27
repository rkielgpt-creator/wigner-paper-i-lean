module
public import OpposingLowUniformIntegral

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

open Flandrin.OpposingCutoff Flandrin.OpposingByParts
variable {ι : Type} {β a b c d r δ μ A ε η K : ℝ}

variable {L V δ₀ e : ℝ} {s : Params} {χ : ℝ → ℂ} {H : VAmplitude} {p : Physical} {g : ℝ}

variable {J : ι → VAmplitude} {f : ι → Params}

theorem ChartMask.from_support (hs : ContDiff ℝ ∞ H)
    (hp : tsupport H ⊆ interiorBox a b c d ×ˢ gBand) :
    ChartMask a b c d H := by
  have ht : IsCompact (tsupport H) :=
    (mask_compact _ _ _ _).of_isClosed_subset (isClosed_tsupport _)
      (fun _ hx => ⟨interior_subset (hp hx).1,(hp hx).2⟩)
  refine ⟨hs,⟨Prod.fst '' tsupport H,(ht.image continuous_fst).isClosed,
    image_subset_iff.mpr (fun _ hx => (hp hx).1),?_⟩,?_⟩
  · intro p hn g
    by_contra h
    exact hn ⟨(p,g),subset_tsupport _ h,rfl⟩
  · intro p g hn
    by_contra h
    exact hn (hp (subset_tsupport _ h)).2

theorem ChartMask.attach (hh : ChartMask a b c d H) {B : VAmplitude}
    (hm : ∀ x ∈ maskBox a b c d, ContDiffAt ℝ ∞ B x) :
    ChartMask a b c d (fun x => H x * B x) := by
  obtain ⟨S,hS,hi,hz⟩ := hh.space
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,⟨S,hS,hi,?_⟩,?_⟩
  · intro x
    by_cases hx : x ∈ maskBox a b c d
    · exact hh.smooth.contDiffAt.mul (hm _ hx)
    · apply (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq
      have hn : ∀ᶠ y in 𝓝 x, y ∉ maskBox a b c d :=
        (mask_compact a b c d).isClosed.isOpen_compl.mem_nhds hx
      filter_upwards [hn] with y hy
      apply mul_eq_zero_of_left
      by_cases hp : y.1 ∈ basicBox a b c d
      · exact hh.band _ _ (fun hg => hy ⟨hp,hg⟩)
      · exact hh.outside hp _
  · intro p hp g
    exact mul_eq_zero_of_left (hz p hp g) _
  · intro p g hg
    exact mul_eq_zero_of_left (hh.band p g hg) _

theorem ChartMask.family {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hh : ChartMask a b c d H) {S : Set E} (hs : IsCompact S)
    {B : E × VPoint → ℂ} (hm : ∀ x ∈ S ×ˢ maskBox a b c d, ContDiffAt ℝ ∞ B x)
    {u : ι → E} (hu : ∀ i, u i ∈ S) :
    MaskFamily a b c d (fun i x => H x * B (u i,x)) := by
  have hc := mask_compact a b c d
  have hb := sections hc hs hm hu
  exact ⟨fun i => hh.attach (hb.smooth i),product (Control.fixed ι hc hh.smooth) hb⟩

/-- This extension past σ = 0 is smooth wherever the
numerator stays nonzero. On those neighborhoods the cutoff vanishes
identically for sufficiently small denominators. -/
def exterior (ζ : ℝ → ℂ) (x : Plane) := if x.1 = 0 then 1 else 1-ζ (x.2/x.1)

structure Gate (ζ : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ ζ
  outside : ∀ t, 2 < |t| → ζ t = 0

theorem Gate.exterior_smooth {ζ : ℝ → ℂ} (h : Gate ζ) {x : Plane} (hx : x.2 ≠ 0) :
    ContDiffAt ℝ ∞ (exterior ζ) x := by
  by_cases hh : x.1 = 0
  · have hn : 2*|x.1| < |x.2| := by simpa only [hh,abs_zero,mul_zero] using abs_pos.mpr hx
    have he : ∀ᶠ y : Plane in 𝓝 x, 2*|y.1| < |y.2| :=
      (isOpen_lt (continuous_const.mul continuous_fst.abs) continuous_snd.abs).mem_nhds hn
    apply (contDiffAt_const (c:=(1:ℂ))).congr_of_eventuallyEq
    filter_upwards [he] with y hy
    by_cases h₁ : y.1 = 0
    · simp only [exterior,h₁,ite_true]
    · have h₂ : 2 < |y.2/y.1| := by rw [abs_div]; exact (lt_div_iff₀ (abs_pos.mpr h₁)).mpr hy
      simp only [exterior,ite_eq_right h₁,h.outside _ h₂,sub_zero]
  · have hc : ContDiffAt ℝ ∞ (fun y : Plane => 1-ζ (y.2/y.1)) x :=
      contDiffAt_const.sub (h.smooth.contDiffAt.comp x (contDiffAt_snd.div contDiffAt_fst hh))
    apply hc.congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt.eventually_ne hh] with y hy
    exact ite_eq_right hy

end Flandrin.OpposingTemporal.Stationary.Low
