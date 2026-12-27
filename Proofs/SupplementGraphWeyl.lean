module
public import SupplementGraphLift

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open scoped Matrix SchwartzMap
open FixedCount FixedCount.Oscillator WignerPaperIFixedPacket Set

def totalSymbol (L : Mat d) (x : PhaseX d) := phaseFactor L (splitP d x)
def totalOp (L : Mat d) := (factor L:ℂ)⁻¹ •
  (physical L).toContinuousLinearEquiv.toContinuousLinearMap

theorem totalSymbol_cont (L : Mat d) : Continuous (totalSymbol L) :=
  (phaseFactor_cont L).comp (splitP d).toContinuousLinearEquiv.continuous

theorem totalSymbol_norm (L : Mat d) (x : PhaseX d) : ‖totalSymbol L x‖ = 1 :=
  phaseFactor_norm _ _

variable {L : Mat d} (hl : L.IsSymm) (hi : IsUnit (1-paperJ d * L).det)

include hl hi in
theorem factor_pos : 0 < factor L := by
  rw [factor,←cayley_det_sign hl]
  exact Real.sqrt_pos.mpr (abs_pos.mpr hi.ne_zero)

include hl hi in
theorem total_packet (z w : Params d) (u v : ℂ) :
    (∫ x, totalSymbol L x * wignerPhase (u • packetLp z) (v • packetLp w) x ∂phaseVolume d) =
      ⟪v • packetLp w,totalOp L (u • packetLp z)⟫ := by
  simp_rw [packet_scaling,mul_left_comm (totalSymbol L _) (u*conj v),
    integral_const_mul]
  have he (x : PhaseX d) : wignerPhase (packetLp z) (packetLp w) x =
      wave z w (splitP d x) := (wave_eq z w (splitP d x)).symm
  simp_rw [he]
  rw [map_smul,inner_smul_right,inner_smul_left]
  have hc := (physical_calibrated hl hi).packet z w
  rw [element,←(phase_split d).integral_comp
    (splitP d).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding] at hc
  change _ = u * (conj v * ⟪packetLp w,(factor L:ℂ)⁻¹ • physical L (packetLp z)⟫)
  rw [inner_smul_right,←matrixElement,←hc,inv_mul_cancel_left₀
      (ofReal_ne_zero.mpr (factor_pos hl hi).ne'),mul_assoc]
  rfl

include hl hi in
theorem total_span {α β : Type*} [Fintype α] [Fintype β]
    (z : α → Fin d → ℂ) (w : β → Fin d → ℂ) (u : α → ℂ) (v : β → ℂ) :
    (∫ x, totalSymbol L x *
      wignerPhase (∑ i, u i • packetLp (z i)) (∑ j, v j • packetLp (w j)) x ∂phaseVolume d) =
    ⟪∑ j, v j • packetLp (w j),totalOp L (∑ i, u i • packetLp (z i))⟫ := by
  have hint (i : α) (j : β) : Integrable
      (fun x => totalSymbol L x *
        wignerPhase (u i • packetLp (z i)) (v j • packetLp (w j)) x) (phaseVolume d) := by
    simp_rw [packet_scaling]
    exact ((wigner_packet_integrable (z i) (w j)).const_mul _).bdd_mul (c := 1)
      (totalSymbol_cont L).aestronglyMeasurable
      (Eventually.of_forall fun x => (totalSymbol_norm _ _).le)
  simp_rw [wignerPhase_finite,Finset.mul_sum,map_sum,inner_sum,sum_inner]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hint i j)]
  exact Finset.sum_congr rfl fun _ _ => total_packet hl hi _ _ _ _

def totalPair (L : Mat d) : Pair d → ℂ :=
  totalSymbol L ∘ (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin d)).symm

theorem pairing_total (L : Mat d) (f g : 𝓢(Vec d,ℂ)) :
    paperPairing (totalPair L) f g = ∫ x, totalSymbol L x *
      wignerPhase (f.toLp 2 volume) (g.toLp 2 volume) x ∂phaseVolume d := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin d)
  have mp : MeasurePreserving e (phaseVolume d) (volume.prod volume) :=
    volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin d)
  unfold paperPairing
  rw [← mp.integral_comp']
  apply integral_congr_ae
  filter_upwards with x
  change totalSymbol L (e.symm (e x)) * paperWigner f g (qCoord x) (pCoord x) = _
  rw [e.symm_apply_apply,paperWigner_eq,schwartz_wignerPhase]

include hl hi in
theorem total_weyl {F G : PhysicalH d}
    (hF : IsSchwartzWave F) (hG : IsSchwartzWave G) :
    (∫ x, totalSymbol L x * wignerPhase F G x ∂phaseVolume d) = ⟪G,totalOp L F⟫ := by
  obtain ⟨f,rfl⟩ := hF
  obtain ⟨g,rfl⟩ := hG
  rw [←pairing_total]
  let S : Set 𝓢(Vec d,ℂ) := ↑(Submodule.span ℂ (range (normalizedPacket d)))
  let T : Set (𝓢(Vec d,ℂ) × 𝓢(Vec d,ℂ)) := {p |
    paperPairing (totalPair L) p.1 p.2 =
      ⟪p.2.toLp 2 volume,totalOp L (p.1.toLp 2 volume)⟫}
  have hm : Measurable (totalPair L) := (totalSymbol_cont L).measurable.comp
    (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin d)).symm.measurable
  have hb : ∀ x, ‖totalPair L x‖ ≤ 1 := fun x => (totalSymbol_norm _ _).le
  have hcont : Continuous (fun f : 𝓢(Vec d,ℂ) => f.toLp 2 volume) :=
    (SchwartzMap.toLpCLM ℂ ℂ 2 volume).continuous
  have ht : IsClosed T := isClosed_eq (paperPairing_continuous _ hm 1 hb)
    ((hcont.comp continuous_snd).inner ((totalOp L).continuous.comp (hcont.comp continuous_fst)))
  have hst : S ×ˢ S ⊆ T := by
    intro p hp
    obtain ⟨_,c,z,hz⟩ := normalizedSpan_L2 p.1 hp.1
    obtain ⟨_,e,w,hw⟩ := normalizedSpan_L2 p.2 hp.2
    change paperPairing (totalPair L) p.1 p.2 =
      ⟪p.2.toLp 2 volume,totalOp L (p.1.toLp 2 volume)⟫
    rw [pairing_total,hz,hw]
    exact total_span hl hi z w c e
  have hd : Dense (S ×ˢ S) := (normalizedPacket_dense d).prod (normalizedPacket_dense d)
  exact ht.closure_subset_iff.mpr hst (hd (f,g))



include hl hi in
theorem physical_symbol {F G : PhysicalH d}
    (hF : IsSchwartzWave F) (hG : IsSchwartzWave G) :
    (∫ x : Phase d, Complex.exp (-I*(qdot L x x:ℂ)) * wg F G x) =
      (Real.sqrt |(1+paperJ d * L).det|:ℂ)⁻¹ * ⟪G,physical L F⟫ := by
  rw [←(phase_split d).integral_comp
    (splitP d).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding]
  have hh := total_weyl hl hi hF hG
  change _ = ⟪G,(factor L:ℂ)⁻¹ • physical L F⟫ at hh
  rw [inner_smul_right] at hh
  exact hh

#print axioms physical_symbol
end Flandrin.Graph
