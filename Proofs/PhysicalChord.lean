module
public import WholeChord

@[expose] public section

noncomputable section
namespace Wigner.Strip.Interior
open Set MeasureTheory Real Filter Topology Wigner.Fock
open scoped Interval SchwartzMap

def chordPair (s : ℝ) (K : Set ℂ) {h : ℝ} (hh : 0 < h) (f k : 𝓢(ℝ, ℂ)) (t : ℝ) : ℂ :=
  ∫ x, (1 - (2 : ℂ)⁻¹ * chordRamp s K t x) * rotatedProduct hh t f k x

variable {R δ ε t a b s : ℝ} {V W K : Set ℂ} {g : ℂ → ℂ}

theorem physical_line_limit (hc : RampChart R δ ε V W K t a b g) (hk : IsCompact K)
    (hp : lineProjection t '' K ⊆ Icc a b) {h : ℝ} (hh : 0 < h) (f k : 𝓢(ℝ, ℂ)) :
    Tendsto (fun s => chordPair s K hh f k t) (𝓝[>] 0)
      (𝓝 (∫ x, lineResponse K t a b g x * rotatedProduct hh t f k x)) := by
  obtain ⟨_, B, hB, hP⟩ := wigner_slice_family hh f k
  obtain ⟨hi, _, hb⟩ := hP t
  have hl := hc.whole_chordRamp hk hp hi hB (fun x _ => hb x)
  have he (L : ℝ → ℂ) : (∫ x, L x * radonSlice (wignerLp h (f.toLp 2) (k.toLp 2)) t x) =
      ∫ x, L x * rotatedProduct hh t f k x := by
    apply integral_congr_ae
    filter_upwards [rotated_marginal hh t f k] with x hx
    exact congrArg (fun z => L x * z) hx
  rw [he (lineResponse K t a b g)] at hl
  exact hl.congr' (Eventually.of_forall fun _ => he _)

#print axioms physical_line_limit

theorem physical_line_regularized (hc : RampChart R δ ε V W K t a b g)
    {h : ℝ} (hh : 0 < h) (f k : 𝓢(ℝ, ℂ)) (hs : s ∈ Ioc 0 δ) :
    (2:ℂ)⁻¹ * ((2 * (π:ℂ))⁻¹ * ∫ x, chordRamp s K t x * rotatedProduct hh t f k x) =
    (2 * (π:ℂ))⁻¹ * (inner ℂ (k.toLp 2 (volume : Measure ℝ)) (f.toLp 2) -
      chordPair s K hh f k t) := by
  obtain ⟨_, hu⟩ := rotated_chordRamp_family R δ ε hh f k
  have hi := (hu hc s hs).1
  have hr : radonSlice (wignerLp h (f.toLp 2) (k.toLp 2)) t =ᵐ[volume] rotatedProduct hh t f k := rotated_marginal hh t f k
  have ht := (radonSlice_integrable (plane_wigner_integrable hh f k) t).congr hr
  have he : (∫ x, rotatedProduct hh t f k x) =
      inner ℂ (k.toLp 2 (volume : Measure ℝ)) (f.toLp 2) := by
    rw [← integral_congr_ae hr, integral_radonSlice (plane_wigner_integrable hh f k),
      ← wigner_total hh]
    simp_rw [wignerLp_schwartz]
  rw [← he, chordPair, ← integral_sub ht hi, mul_left_comm, ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  ring

#print axioms physical_line_regularized
end Wigner.Strip.Interior
