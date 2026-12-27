module
public import SupplementGraphChirp

@[expose] public section

/-! # Extending the exact physical chirp identity from packets by continuity -/

noncomputable section
namespace Flandrin.Graph
open Complex FixedCount FixedCount.Oscillator MeasureTheory Filter WignerPaperIFixedPacket Set
open scoped ComplexConjugate ComplexInnerProductSpace SchwartzMap

variable {d : ℕ}

def radialPair (s : Fin d → ℝ) : Pair d → ℂ :=
  radialSymbol s ∘ (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin d)).symm

theorem pairing_radial (s : Fin d → ℝ) (f g : 𝓢(Vec d,ℂ)) :
    paperPairing (radialPair s) f g = ∫ x, radialSymbol s x *
      wignerPhase (f.toLp 2 volume) (g.toLp 2 volume) x ∂phaseVolume d := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin d)
  have mp : MeasurePreserving e (phaseVolume d) (volume.prod volume) :=
    volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin d)
  unfold paperPairing
  rw [← mp.integral_comp']
  apply integral_congr_ae
  filter_upwards with x
  change radialSymbol s (e.symm (e x)) * paperWigner f g (qCoord x) (pCoord x) = _
  rw [e.symm_apply_apply,paperWigner_eq,schwartz_wignerPhase]

theorem radial_axis (s : Fin d → ℝ) {F G : PhysicalH d}
    (hF : IsSchwartzWave F) (hG : IsSchwartzWave G) :
    (∫ x, radialSymbol s x * wignerPhase F G x ∂phaseVolume d) = ⟪G,operator s F⟫ := by
  obtain ⟨f,rfl⟩ := hF
  obtain ⟨g,rfl⟩ := hG
  rw [←pairing_radial]
  let S : Set 𝓢(Vec d,ℂ) := ↑(Submodule.span ℂ (range (normalizedPacket d)))
  let T : Set (𝓢(Vec d,ℂ) × 𝓢(Vec d,ℂ)) := {p |
    paperPairing (radialPair s) p.1 p.2 =
      ⟪p.2.toLp 2 volume,operator s (p.1.toLp 2 volume)⟫}
  have hm : Measurable (radialPair s) := (radialSymbol_cont s).measurable.comp
    (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin d)).symm.measurable
  have hb : ∀ x, ‖radialPair s x‖ ≤ 1 := fun x => (radialSymbol_norm _ _).le
  have hl : Continuous (fun f : 𝓢(Vec d,ℂ) => f.toLp 2 volume) :=
    (SchwartzMap.toLpCLM ℂ ℂ 2 volume).continuous
  have ht : IsClosed T := isClosed_eq (paperPairing_continuous _ hm 1 hb)
    ((hl.comp continuous_snd).inner ((operator s).continuous.comp (hl.comp continuous_fst)))
  have hst : S ×ˢ S ⊆ T := by
    intro p hp
    obtain ⟨_,c,z,hz⟩ := normalizedSpan_L2 p.1 hp.1
    obtain ⟨_,e,w,hw⟩ := normalizedSpan_L2 p.2 hp.2
    change paperPairing (radialPair s) p.1 p.2 =
      ⟪p.2.toLp 2 volume,operator s (p.1.toLp 2 volume)⟫
    rw [pairing_radial,hz,hw]
    exact radial_span s z w c e
  have hd : Dense (S ×ˢ S) := (normalizedPacket_dense d).prod (normalizedPacket_dense d)
  exact ht.closure_subset_iff.mpr hst (hd (f,g))

theorem radial_unitary (s : Fin d → ℝ) {F G : PhysicalH d}
    (hF : IsSchwartzWave F) (hG : IsSchwartzWave G) :
    supplementAxisNormScalarDot s * (∫ x, radialSymbol s x * wignerPhase F G x ∂phaseVolume d) =
      ⟪G,supplementAxisUnitaryDot s F⟫ := by
  rw [radial_axis s hF hG,supplementAxisUnitary_apply_dot]
  exact (inner_smul_right G (operator s F) (supplementAxisNormScalarDot s)).symm

#print axioms radial_unitary
end Flandrin.Graph
