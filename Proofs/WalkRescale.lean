module
public import WalkMean
public import WalkUnitary
public import WalkAreaScale
public import WalkVacuumScale

@[expose] public section

/-!
# Spatial dilation on the localization operator and its probes

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of setup.tex 33-41
and walk.tex 112-116 at d453a6b7, using Account 5's parity formula.
-/
noncomputable section
namespace Wigner.Walk
open Wigner.Fock Wigner.Strip.Interior MeasureTheory Real

theorem parity_scale {b : ℝ} (hb : 0 < b) (h : ℝ) (z : ℂ) (f : WaveSpace) :
    parity h (b • z) (waveDilate hb f) = waveDilate hb (parity (h / b^2) z f) := by
  have ha := (Measure.measurePreserving_sub_left (volume : Measure ℝ)
    (2 * (b • z).re)).quasiMeasurePreserving.ae (waveDilate_ae hb f)
  have hd := ae_div hb (P := fun x => parityIsometry (h / b^2) z.re z.im f x =
    parityWave (h / b^2) z.re z.im f x) (parity_ae _ _ _ _)
  apply Lp.ext
  filter_upwards [parity_ae h (b • z).re (b • z).im (waveDilate hb f),
    waveDilate_ae hb (parity (h / b^2) z f), ha, hd] with x hx hy ha' hd'
  unfold parity at *
  rw [hx, hy, hd', parityWave, parityWave, ha']
  simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  have hr : (2 * (b * z.re) - x) / b = 2 * z.re - x / b := by field_simp
  have hp : b * z.im * (2 * (x - b * z.re)) / h =
      z.im * (2 * (x / b - z.re)) / (h / b^2) := by
    by_cases hh : h = 0
    · simp [hh]
    field_simp
  rw [hr, Fock.oscillation, Fock.oscillation, hp, mul_left_comm]

theorem disp_scale {b : ℝ} (hb : 0 < b) (h : ℝ) (z : ℂ) (f : WaveSpace) :
    disp h (b • z) (waveDilate hb f) = waveDilate hb (disp (h / b^2) z f) := by
  change parity h ((b • z) / 2) (parity h 0 (waveDilate hb f)) =
    waveDilate hb (parity (h / b^2) (z / 2) (parity (h / b^2) 0 f))
  rw [show (b • z) / 2 = b • (z / 2) by rw [smul_div_assoc],
    show parity h 0 (waveDilate hb f) = waveDilate hb (parity (h / b^2) 0 f) by
      simpa using parity_scale hb h 0 f, parity_scale]

theorem wigner_scale {b h : ℝ} (hb : 0 < b) (hh : 0 < h) (f g : WaveSpace) (z : ℂ) :
    (b : ℂ)^2 * wignerLp h (waveDilate hb f) (waveDilate hb g) (b • z) =
      wignerLp (h / b^2) f g z := by
  rw [wignerLp_inner, wignerLp_inner]
  have he := parity_scale hb h z g
  unfold parity at he
  rw [he, LinearIsometryEquiv.inner_map_map]
  push_cast
  have hb' : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  field_simp

theorem probe_scale {b h : ℝ} (hb : 0 < b) (hh : 0 < h) (z : ℂ) :
    waveDilate hb (probe (show 0 < h/b^2 by positivity) z) = probe hh (b • z) := by
  rw [probe, ← disp_scale, vacuum_scale_lp hb hh _ (waveDilate_ae hb)]
  rfl

theorem scaled_compact {K : Set ℂ} (hk : IsCompact K) (b : ℝ) :
    IsCompact ((fun z : ℂ => b • z) '' K) := hk.image (by fun_prop)

theorem localization_scale {b h : ℝ} (hb : 0 < b) (hh : 0 < h) {K : Set ℂ}
    (hk : IsCompact K) (f : WaveSpace) :
    localization hh (scaled_compact hk b) (waveDilate hb f) =
      waveDilate hb (localization (show 0 < h/b^2 by positivity) hk f) := by
  apply ext_inner_left ℂ
  intro g
  obtain ⟨g, rfl⟩ := (waveDilate hb).surjective g
  rw [LinearIsometryEquiv.inner_map_map, localization_inner, localization_inner, area_scale hb,
    ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall (wigner_scale hb hh f g))

theorem spectrum_scale {b h : ℝ} (hb : 0 < b) (hh : 0 < h) {K : Set ℂ}
    (hk : IsCompact K) :
    spectrum ℝ (localization hh (scaled_compact hk b)) =
      spectrum ℝ (localization (show 0 < h/b^2 by positivity) hk) :=
  spectrum_unitary (waveDilate hb) _ _ (localization_scale hb hh hk)

#print axioms parity_scale
#print axioms probe_scale
#print axioms localization_scale
#print axioms spectrum_scale
end Wigner.Walk
